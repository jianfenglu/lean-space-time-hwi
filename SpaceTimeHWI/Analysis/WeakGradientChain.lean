/-
Bounded C1 chain rules for genuine weak directional gradients.
-/
module

public import SpaceTimeHWI.Analysis.WeakGradient
import SpaceTimeHWI.Analysis.WeakConvolution
import SpaceTimeHWI.Analysis.WeakGradientProduct
import SpaceTimeHWI.Analysis.MeasurePreservingAverage
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bounded C1 weak chain rule

The scalar input and its weak gradient remain actual locally integrable
representatives. Smooth compact convolutions supply classical derivatives;
actual L1 convergence and bounded compact-test multipliers pass their chain
identities to the original function. No original differentiability or
desired nonlinear-gradient convergence is assumed.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter TopologicalSpace
open scoped Topology Convolution ContDiff Distributions RealInnerProductSpace
  BoundedContinuousFunction

namespace SpaceTimeHWI.Analysis

section Pairings

variable {α V : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem tendsto_integral_bounded_mul_pairing
    {f : ℕ → α → V} {g : α → V} {a : ℕ → α → ℝ} {b : α → ℝ} {C : ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (ha : ∀ n, AEStronglyMeasurable (a n) μ) (hC : 0 ≤ C)
    (hab : ∀ n, ∀ᵐ x ∂μ, ‖a n x‖ ≤ C)
    (halim : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (b x)))
    (hflim : Tendsto (fun n => ∫ x, ‖f n x - g x‖ ∂μ) atTop (𝓝 0)) (v : V) :
    Tendsto (fun n => ∫ x, a n x * ⟪f n x, v⟫ ∂μ) atTop
      (𝓝 (∫ x, b x * ⟪g x, v⟫ ∂μ)) := by
  have hpoint {a₀ : ℝ} {w : V} (ha₀ : ‖a₀‖ ≤ C) :
      ‖a₀ * ⟪w, v⟫‖ ≤ (C * ‖v‖) * ‖w‖ := by
    calc
      _ = ‖a₀‖ * ‖⟪w, v⟫‖ := norm_mul _ _
      _ ≤ C * (‖w‖ * ‖v‖) :=
        mul_le_mul ha₀ (norm_inner_le_norm w v) (norm_nonneg _) hC
      _ = _ := by ring
  have hmain : Tendsto (fun n => ∫ x, a n x * ⟪g x, v⟫ ∂μ) atTop
      (𝓝 (∫ x, b x * ⟪g x, v⟫ ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x => (C * ‖v‖) * ‖g x‖)
      (fun n => (ha n).mul (hg.inner_const v).aestronglyMeasurable)
      (hg.norm.const_mul _) (fun n => (hab n).mono fun _ hx => hpoint hx)
    exact halim.mono fun x hx => hx.mul_const _
  have herror : Tendsto (fun n => ∫ x, a n x * ⟪f n x - g x, v⟫ ∂μ) atTop
      (𝓝 0) := by
    apply squeeze_zero_norm
      (fun n => (norm_integral_le_of_norm_le (((hf n).sub hg).norm.const_mul (C * ‖v‖))
        ((hab n).mono fun _ hx => hpoint hx)).trans_eq (integral_const_mul _ _))
    simpa only [mul_zero, Pi.sub_apply] using
      (tendsto_const_nhds (x := C * ‖v‖)).mul hflim
  have heq (n : ℕ) : (∫ x, a n x * ⟪f n x, v⟫ ∂μ) =
      (∫ x, a n x * ⟪f n x - g x, v⟫ ∂μ) +
        ∫ x, a n x * ⟪g x, v⟫ ∂μ := by
    have hi₁ := ((hf n).inner_const v).bdd_mul (ha n) (hab n)
    have hi₂ := (hg.inner_const v).bdd_mul (ha n) (hab n)
    have hsub : (∫ x, a n x * ⟪f n x - g x, v⟫ ∂μ) =
        (∫ x, a n x * ⟪f n x, v⟫ ∂μ) -
          ∫ x, a n x * ⟪g x, v⟫ ∂μ := by
      simp_rw [inner_sub_left, mul_sub]
      exact integral_sub hi₁ hi₂
    linarith
  simpa only [heq, zero_add] using herror.add hmain

end Pairings

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]
  [Measure.IsNegInvariant (volume : Measure X)]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [Measure.IsNegInvariant (volume : Measure X)] in
private theorem tendsto_integral_norm_sub_bump_convolution
    {φ : ℕ → ContDiffBump (0 : X)} (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0))
    {G : X → V} (hG : Integrable G volume) :
    Tendsto (fun n => ∫ x,
      ‖((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G) x - G x‖)
      atTop (𝓝 0) := by
  have hint (n : ℕ) : Integrable
      ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G) volume :=
    (φ n).integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hG
  have ht := tendsto_toL1_measurePreserving_average_of_support_tendsto
    (A := fun y x : X => x - y) (μ := (volume : Measure X)) (ν := (volume : Measure X))
    (by fun_prop) (fun y => measurePreserving_sub_right volume y)
    (p₀ := (0 : X)) (fun x => sub_zero x)
    (fun n => (φ n).integrable_normed) hG (fun n => (φ n).nonneg_normed)
    (fun n => (φ n).integral_normed) (ContDiffBump.tendsto_support_normed_smallSets hφ)
  change Tendsto (fun n => (hint n).toL1
    ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G)) atTop (𝓝 (hG.toL1 G)) at ht
  have hn := tendsto_iff_norm_sub_tendsto_zero.mp ht
  have heq (n : ℕ) : ‖(hint n).toL1
      ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G) - hG.toL1 G‖ =
      ∫ x, ‖((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G) x - G x‖ := by
    rw [← Integrable.toL1_sub _ _ (hint n) hG, L1.norm_of_fun_eq_integral_norm]
    rfl
  exact hn.congr' (Eventually.of_forall heq)

/-- A bounded C1 scalar map with bounded derivative satisfies the genuine
weak chain rule. The original gradient is explicitly globally L1 in this
ordinary helper; compact localization will remove that hypothesis. -/
theorem HasWeakGradientAlong.comp_of_integrable_gradient
    {L : V →L[ℝ] X} {u : X → ℝ} {G : X → V}
    (h : HasWeakGradientAlong (⊤ : Opens X) L u G)
    (hG : Integrable G volume) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    {B C : ℝ} (hB : ∀ r, ‖β r‖ ≤ B) (hC : ∀ r, ‖deriv β r‖ ≤ C) :
    HasWeakGradientAlong (⊤ : Opens X) L (fun x => β (u x))
      (fun x => deriv β (u x) • G x) := by
  have hC0 : 0 ≤ C := (norm_nonneg (deriv β 0)).trans (hC 0)
  have huloc : LocallyIntegrable u volume := locallyIntegrableOn_univ.mp h.1
  have hum : AEStronglyMeasurable u volume := huloc.aestronglyMeasurable
  have hβd : Continuous (deriv β) := hβ.continuous_deriv (by decide)
  have hβuloc : LocallyIntegrable (fun x => β (u x)) volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    exact Measure.integrableOn_of_bounded hK.measure_ne_top
      (hβ.continuous.comp_aestronglyMeasurable hum)
      (Eventually.of_forall fun x => hB (u x))
  have hnewG : Integrable (fun x => deriv β (u x) • G x) volume :=
    hG.bdd_smul C (hβd.comp_aestronglyMeasurable hum)
      (Eventually.of_forall fun x => hC (u x))
  refine ⟨hβuloc.locallyIntegrableOn _, hnewG.locallyIntegrable.locallyIntegrableOn _, ?_⟩
  intro φ v
  simp only [Opens.coe_top, Measure.restrict_univ]
  let bump (n : ℕ) : ContDiffBump (0 : X) :=
    { rIn := ((n : ℝ) + 1)⁻¹
      rOut := 2 * ((n : ℝ) + 1)⁻¹
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hinv : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith }
  have hrad : Tendsto (fun n : ℕ => (bump n).rOut) atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [bump, mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hi
  let un (n : ℕ) := (bump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] u
  let Gn (n : ℕ) := (bump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G
  have hθ (n : ℕ) : ContDiff ℝ ∞ ((bump n).normed volume) := (bump n).contDiff_normed
  have hun (n : ℕ) : ContDiff ℝ ∞ (un n) :=
    (bump n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (hθ n) huloc
  have hGn (n : ℕ) : Continuous (Gn n) :=
    ((bump n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (hθ n) hG.locallyIntegrable).continuous
  have hGni (n : ℕ) : Integrable (Gn n) volume :=
    (bump n).integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hG
  have hGlim : Tendsto (fun n => ∫ x, ‖Gn n x - G x‖) atTop (𝓝 0) :=
    tendsto_integral_norm_sub_bump_convolution hrad hG
  have hulim : ∀ᵐ x ∂volume, Tendsto (fun n => un n x) atTop (𝓝 (u x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hrad
      (K := (2 : ℝ)) (Eventually.of_forall fun _ => le_rfl) huloc
  have hchain (n : ℕ) : HasWeakGradientAlong (⊤ : Opens X) L
      (fun x => β (un n x)) (fun x => deriv β (un n x) • Gn n x) := by
    apply hasWeakGradientAlong_of_contDiff
      (hβ.comp ((hun n).of_le (by simp))) ((hβd.comp (hun n).continuous).smul (hGn n))
    intro x v'
    have hd := ((hβ.differentiable (by decide) (un n x)).hasDerivAt).comp_hasFDerivAt x
      (((hun n).differentiable (by simp) x).hasFDerivAt)
    rw [hd.fderiv]
    change deriv β (un n x) * fderiv ℝ (un n) x (L v') =
      ⟪deriv β (un n x) • Gn n x, v'⟫
    rw [inner_smul_left, conj_trivial]
    rw [h.fderiv_convolution (hθ n) (bump n).hasCompactSupport_normed]
  let ψ : 𝓓((⊤ : Opens X), ℝ) := TestFunction.lineDerivCLM ℝ (L v) φ
  have hψ (x : X) : ψ x = fderiv ℝ φ x (L v) := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ (by simp)]
  have hDi : Integrable (fun x => fderiv ℝ φ x (L v)) volume := by
    exact (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).congr
      (Eventually.of_forall hψ)
  have hDc : Continuous (fun x => fderiv ℝ φ x (L v)) := by
    exact ψ.continuous.congr hψ
  have hleft : Tendsto (fun n => ∫ x, β (un n x) * fderiv ℝ φ x (L v)) atTop
      (𝓝 (∫ x, β (u x) * fderiv ℝ φ x (L v))) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x => B * ‖fderiv ℝ φ x (L v)‖)
      (fun n => ((hβ.continuous.comp (hun n).continuous).mul hDc).aestronglyMeasurable)
      (hDi.norm.const_mul B)
    · intro n
      exact Eventually.of_forall fun x => by
        change ‖β (un n x) * fderiv ℝ φ x (L v)‖ ≤ B * ‖fderiv ℝ φ x (L v)‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB (un n x)) (norm_nonneg _)
    · exact hulim.mono fun x hx => ((hβ.continuous.tendsto (u x)).comp hx).mul_const _
  have hright : Tendsto (fun n => ∫ x, φ x * ⟪deriv β (un n x) • Gn n x, v⟫) atTop
      (𝓝 (∫ x, φ x * ⟪deriv β (u x) • G x, v⟫)) := by
    have ha (n : ℕ) : AEStronglyMeasurable (fun x => φ x * deriv β (un n x)) volume :=
      (φ.continuous.mul (hβd.comp (hun n).continuous)).aestronglyMeasurable
    have hbound (n : ℕ) : ∀ᵐ x ∂volume,
        ‖φ x * deriv β (un n x)‖ ≤ ‖(φ : X →ᵇ ℝ)‖ * C :=
      Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul ((φ : X →ᵇ ℝ).norm_coe_le_norm x) (hC (un n x))
          (norm_nonneg _) (norm_nonneg _)
    have halim : ∀ᵐ x ∂volume, Tendsto (fun n => φ x * deriv β (un n x)) atTop
        (𝓝 (φ x * deriv β (u x))) :=
      hulim.mono fun x hx => ((hβd.tendsto (u x)).comp hx).const_mul _
    simpa only [inner_smul_left, conj_trivial, mul_assoc] using
      tendsto_integral_bounded_mul_pairing hGni hG ha
        (mul_nonneg (norm_nonneg _) hC0) hbound halim hGlim v
  have heq (n : ℕ) : (∫ x, β (un n x) * fderiv ℝ φ x (L v)) =
      -(∫ x, φ x * ⟪deriv β (un n x) • Gn n x, v⟫) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using (hchain n).2.2 φ v
  exact tendsto_nhds_unique hleft (hright.neg.congr'
    (Eventually.of_forall fun n => (heq n).symm))

/-- A bounded C1 scalar map with bounded derivative obeys the actual local
weak chain rule. Only the local integrability contained in the genuine weak
gradient relation is assumed. Compact cutoffs remove any global L1 premise. -/
theorem HasWeakGradientAlong.comp_bounded
    {L : V →L[ℝ] X} {u : X → ℝ} {G : X → V}
    (h : HasWeakGradientAlong (⊤ : Opens X) L u G)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    {B C : ℝ} (hB : ∀ r, ‖β r‖ ≤ B) (hC : ∀ r, ‖deriv β r‖ ≤ C) :
    HasWeakGradientAlong (⊤ : Opens X) L (fun x => β (u x))
      (fun x => deriv β (u x) • G x) := by
  have huloc : LocallyIntegrable u volume := locallyIntegrableOn_univ.mp h.1
  have hGloc : LocallyIntegrable G volume := locallyIntegrableOn_univ.mp h.2.1
  have hum : AEStronglyMeasurable u volume := huloc.aestronglyMeasurable
  have hβd : Continuous (deriv β) := hβ.continuous_deriv (by decide)
  have hβuloc : LocallyIntegrable (fun x => β (u x)) volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    exact Measure.integrableOn_of_bounded hK.measure_ne_top
      (hβ.continuous.comp_aestronglyMeasurable hum)
      (Eventually.of_forall fun x => hB (u x))
  have hnewG : LocallyIntegrable (fun x => deriv β (u x) • G x) volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    exact (hGloc.integrableOn_isCompact hK).bdd_smul C
      (hβd.comp_aestronglyMeasurable hum).restrict
      (Eventually.of_forall fun x => hC (u x))
  refine ⟨hβuloc.locallyIntegrableOn _, hnewG.locallyIntegrableOn _, ?_⟩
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
  have hGχ : Integrable (fun x => χ x • G x + u x • H x) volume :=
    (hGloc.integrable_smul_left_of_hasCompactSupport χ.continuous χ.hasCompactSupport).add
      (huloc.integrable_smul_right_of_hasCompactSupport hH hcH)
  have hχ := (h.mul_smooth hχsmooth).comp_of_integrable_gradient hGχ hβ hB hC
  have hone (x : X) (hx : x ∈ K) : χ x = 1 :=
    χ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hKr hx))
  have hzero (x : X) (hx : x ∈ K) : H x = 0 := by
    have heq : fderiv ℝ χ x = 0 := by
      have hd := (χ.eventuallyEq_one_of_mem_ball (hKr hx)).fderiv_eq (𝕜 := ℝ)
      change fderiv ℝ (χ : X → ℝ) x = fderiv ℝ (fun _ : X => (1 : ℝ)) x at hd
      simpa only [fderiv_const_apply] using hd
    simp only [H, heq, ContinuousLinearMap.zero_comp, map_zero]
  have htest := hχ.2.2 φ v
  have hleft : (∫ x in (⊤ : Opens X), β (χ x * u x) * fderiv ℝ φ x (L v)) =
      ∫ x in (⊤ : Opens X), β (u x) * fderiv ℝ φ x (L v) := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ K
    · rw [hone x hx, one_mul]
    · have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hx (.inr hmem))
      rw [← hψ, hψ0, mul_zero, mul_zero]
  have hright :
      (∫ x in (⊤ : Opens X), φ x *
        ⟪deriv β (χ x * u x) • (χ x • G x + u x • H x), v⟫) =
      ∫ x in (⊤ : Opens X), φ x * ⟪deriv β (u x) • G x, v⟫ := by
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
