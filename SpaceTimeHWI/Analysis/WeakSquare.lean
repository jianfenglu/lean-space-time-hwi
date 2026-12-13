/-
The actual weak square rule under global L2 hypotheses.
-/
module

public import SpaceTimeHWI.Analysis.WeakGradient
import SpaceTimeHWI.Analysis.ConvolutionL2
import SpaceTimeHWI.Analysis.WeakConvolution
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weak square rule from actual L2 approximation

Genuine normalized smooth convolutions approximate the function and its weak
directional gradient in L2. Testing the original weak relation against the
product of a compact test and a smoothed function, then using the continuous
Hölder maps into L1, proves the square rule without smoothness of the original
function. Global Lebesgue L2 hypotheses are explicit in this ordinary helper;
source Fisher information requires the later compact-localization bridge.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology Convolution ContDiff Distributions RealInnerProductSpace

namespace SpaceTimeHWI.Analysis

section Products

variable {α E F H ι : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter ι}

private theorem holder_toLp_eq
    (B : E →L[ℝ] F →L[ℝ] H) {f : α → E} {g : α → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    B.holderL μ 2 2 1 (hf.toLp f) (hg.toLp g) =
      (B.memLp_of_bilin 1 hf hg).toLp (fun x => B (f x) (g x)) := by
  change B.holder 1 (hf.toLp f) (hg.toLp g) = _
  apply Lp.ext
  filter_upwards [B.coeFn_holder (r := 1) (hf.toLp f) (hg.toLp g),
    hf.coeFn_toLp, hg.coeFn_toLp, (B.memLp_of_bilin 1 hf hg).coeFn_toLp]
    with x hB hx hy ht
  rw [hB, hx, hy, ht]

private theorem tendsto_toLp_one_bilin
    (B : E →L[ℝ] F →L[ℝ] H)
    {f : α → E} {g : α → F} {fn : ι → α → E} {gn : ι → α → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfn : ∀ i, MemLp (fn i) 2 μ) (hgn : ∀ i, MemLp (gn i) 2 μ)
    (hf_lim : Tendsto (fun i => (hfn i).toLp (fn i)) l (𝓝 (hf.toLp f)))
    (hg_lim : Tendsto (fun i => (hgn i).toLp (gn i)) l (𝓝 (hg.toLp g))) :
    Tendsto (fun i => (B.memLp_of_bilin 1 (hfn i) (hgn i)).toLp
      (fun x => B (fn i x) (gn i x))) l
      (𝓝 ((B.memLp_of_bilin 1 hf hg).toLp (fun x => B (f x) (g x)))) := by
  have hcont := (B.holderL μ 2 2 1).continuous₂.tendsto (hf.toLp f, hg.toLp g)
  have hlim := hcont.comp (hf_lim.prodMk_nhds hg_lim)
  change Tendsto (fun i => B.holderL μ 2 2 1 ((hfn i).toLp (fn i))
    ((hgn i).toLp (gn i))) l (𝓝 (B.holderL μ 2 2 1 (hf.toLp f) (hg.toLp g))) at hlim
  simpa only [holder_toLp_eq] using hlim

private theorem tendsto_integral_bilin_test [CompleteSpace H]
    (B : E →L[ℝ] F →L[ℝ] H)
    {f : α → E} {fn : ι → α → E} {w : α → F}
    (hf : MemLp f 1 μ) (hfn : ∀ i, MemLp (fn i) 1 μ) (hw : MemLp w ∞ μ)
    (hlim : Tendsto (fun i => (hfn i).toLp (fn i)) l (𝓝 (hf.toLp f))) :
    Tendsto (fun i => ∫ x, B (fn i x) (w x) ∂μ) l
      (𝓝 (∫ x, B (f x) (w x) ∂μ)) := by
  have heq {a : α → E} (ha : MemLp a 1 μ) :
      B.lpPairing μ 1 ∞ (ha.toLp a) (hw.toLp w) =
        ∫ x, B (a x) (w x) ∂μ := by
    rw [B.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp, hw.coeFn_toLp] with x hx hwx
    rw [hx, hwx]
  have hcont := ((B.lpPairing μ 1 ∞).flip (hw.toLp w)).continuous.tendsto (hf.toLp f)
  have hout := hcont.comp hlim
  change Tendsto (fun i => B.lpPairing μ 1 ∞ ((hfn i).toLp (fn i)) (hw.toLp w)) l
    (𝓝 (B.lpPairing μ 1 ∞ (hf.toLp f) (hw.toLp w))) at hout
  simpa only [heq] using hout

end Products

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]
  [Measure.IsNegInvariant (volume : Measure X)]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A genuine weak square rule under explicit global Lebesgue L2 hypotheses.
The original function and its weak gradient need not be smooth. -/
theorem HasWeakGradientAlong.square_of_memLp
    {L : V →L[ℝ] X} {u : X → ℝ} {G : X → V}
    (h : HasWeakGradientAlong (⊤ : Opens X) L u G)
    (hu : MemLp u 2) (hG : MemLp G 2) :
    HasWeakGradientAlong (⊤ : Opens X) L (fun x => u x ^ 2)
      (fun x => (2 * u x) • G x) := by
  let M : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let S : ℝ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ
  have hu2 : Integrable (fun x => u x ^ 2) := by
    simpa only [M, ContinuousLinearMap.mul_apply', pow_two] using
      (memLp_one_iff_integrable.mp (M.memLp_of_bilin 1 hu hu))
  have huG : Integrable (fun x => u x • G x) :=
    memLp_one_iff_integrable.mp (S.memLp_of_bilin 1 hu hG)
  have h2uG : Integrable (fun x => (2 * u x) • G x) := by
    refine (huG.smul (2 : ℝ)).congr (Eventually.of_forall fun x => ?_)
    exact smul_smul (2 : ℝ) (u x) (G x)
  refine ⟨hu2.locallyIntegrable.locallyIntegrableOn _,
    h2uG.locallyIntegrable.locallyIntegrableOn _, ?_⟩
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
  have hun (n : ℕ) : MemLp (un n) 2 :=
    memLp_convolution_two (bump n).integrable_normed (bump n).nonneg_normed
      (bump n).integral_normed hu
  have hGn (n : ℕ) : MemLp (Gn n) 2 :=
    memLp_convolution_two (bump n).integrable_normed (bump n).nonneg_normed
      (bump n).integral_normed hG
  have hulim : Tendsto (fun n => (hun n).toLp (un n)) atTop (𝓝 (hu.toLp u)) :=
    tendsto_toLp_two_bump_convolution hrad hu
  have hGlim : Tendsto (fun n => (hGn n).toLp (Gn n)) atTop (𝓝 (hG.toLp G)) :=
    tendsto_toLp_two_bump_convolution hrad hG
  have hsmooth (n : ℕ) : ContDiff ℝ ∞ (un n) :=
    (bump n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (bump n).contDiff_normed
      (locallyIntegrableOn_univ.mp h.1)
  have hderiv (n : ℕ) (x : X) : fderiv ℝ (un n) x (L v) = ⟪Gn n x, v⟫ :=
    h.fderiv_convolution (bump n).contDiff_normed (bump n).hasCompactSupport_normed x v
  let ψ : 𝓓((⊤ : Opens X), ℝ) := TestFunction.lineDerivCLM ℝ (L v) φ
  have hψ (x : X) : ψ x = fderiv ℝ φ x (L v) := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ (by simp)]
  let I : V →L[ℝ] ℝ →L[ℝ] ℝ :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (innerSL ℝ v)).flip
  have hI (b : V) (a : ℝ) : I b a = a * ⟪b, v⟫ := by
    change a * ⟪v, b⟫ = _
    rw [real_inner_comm v b]
  have hA : Tendsto (fun n => ∫ x, un n x * u x * fderiv ℝ φ x (L v)) atTop
      (𝓝 (∫ x, u x ^ 2 * fderiv ℝ φ x (L v))) := by
    have hp := tendsto_toLp_one_bilin M hu hu hun (fun _ => hu) hulim tendsto_const_nhds
    have ht := tendsto_integral_bilin_test M (M.memLp_of_bilin 1 hu hu)
      (fun n => M.memLp_of_bilin 1 (hun n) hu) ψ.memLp_top hp
    simpa only [M, ContinuousLinearMap.mul_apply', hψ, pow_two] using ht
  have hB : Tendsto (fun n => ∫ x, φ x * ⟪un n x • G x, v⟫) atTop
      (𝓝 (∫ x, φ x * ⟪u x • G x, v⟫)) := by
    have hp := tendsto_toLp_one_bilin S hu hG hun (fun _ => hG) hulim tendsto_const_nhds
    have ht := tendsto_integral_bilin_test I (S.memLp_of_bilin 1 hu hG)
      (fun n => S.memLp_of_bilin 1 (hun n) hG) φ.memLp_top hp
    simpa only [S, ContinuousLinearMap.lsmul_apply, hI] using ht
  have hC : Tendsto (fun n => ∫ x, φ x * ⟪u x • Gn n x, v⟫) atTop
      (𝓝 (∫ x, φ x * ⟪u x • G x, v⟫)) := by
    have hp := tendsto_toLp_one_bilin S hu hG (fun _ => hu) hGn tendsto_const_nhds hGlim
    have ht := tendsto_integral_bilin_test I (S.memLp_of_bilin 1 hu hG)
      (fun n => S.memLp_of_bilin 1 hu (hGn n)) φ.memLp_top hp
    simpa only [S, ContinuousLinearMap.lsmul_apply, hI] using ht
  have heq (n : ℕ) : (∫ x, φ x * ⟪un n x • G x, v⟫) =
      -(∫ x, un n x * u x * fderiv ℝ φ x (L v)) -
        ∫ x, φ x * ⟪u x • Gn n x, v⟫ := by
    obtain ⟨-, -, -, htest⟩ := h.weighted_test (hsmooth n) φ v
    simp only [Opens.coe_top, Measure.restrict_univ] at htest
    have hleft : (∫ x, φ x * ⟪un n x • G x, v⟫) =
        ∫ x, un n x * φ x * ⟪G x, v⟫ := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [inner_smul_left, conj_trivial]
      ring
    have hright : (∫ x, φ x * ⟪u x • Gn n x, v⟫) =
        ∫ x, u x * φ x * fderiv ℝ (un n) x (L v) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hderiv]
      simp only [inner_smul_left, conj_trivial]
      ring
    rw [hleft, hright]
    exact htest
  have hlim_eq := tendsto_nhds_unique hB
    ((hA.neg.sub hC).congr' (Eventually.of_forall fun n => (heq n).symm))
  have hdouble : (∫ x, φ x * ⟪(2 * u x) • G x, v⟫) =
      2 * ∫ x, φ x * ⟪u x • G x, v⟫ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [inner_smul_left, conj_trivial]
    ring
  rw [hdouble]
  linarith

end SpaceTimeHWI.Analysis

end
