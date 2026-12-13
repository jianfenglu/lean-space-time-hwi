/-
Comparison inequality for smooth compactly supported paths without upper Hessian bounds
(Li--Lu, arXiv:2611.04831v2, Lemma 4.3).
-/
module

public import SpaceTimeHWI.Frozen.EnergyIntegrability
public import SpaceTimeHWI.Frozen.TransportStability
public import SpaceTimeHWI.Kinetic.RegularComparison
import SpaceTimeHWI.Analysis.Semiconvex
import SpaceTimeHWI.Analysis.WeakGradient
import SpaceTimeHWI.Probability.ConditionalEntropy
import SpaceTimeHWI.Probability.EntropyMoment
import SpaceTimeHWI.Probability.GaussianEntropy
import SpaceTimeHWI.Probability.Marginal
import SpaceTimeHWI.Transport.MapUniqueness
import SpaceTimeHWI.Transport.PhaseDensity
import SpaceTimeHWI.Transport.TotalVariationWasserstein
import SpaceTimeHWI.Transport.WassersteinMap
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison for compactly supported paths (`lem:compact-comparison`)

Under semiconvexity `∇²U ⪰ K Id` (with NO upper bound on `∇²U`), and a smooth normalized
compactly supported density-current pair `(ρ, F)` of finite quadratic action solving the
controlled kinetic continuity equation, we prove `lem:compact-comparison`:
1. Transfer to the standard Gaussian potential `Ũ(x) = ‖x‖² / 2` (`K̃ = 1`, `‖∇²Ũ‖_∞ ≤ 1`)
   with adjusted current `F̃ = F + ρ • (∇Ũ - ∇U)`.
2. Mix `(ρ, F̃)` with equilibrium `(1 - δ) ρ + δ w̃` (`δ_n = (n + 2)⁻¹`), apply Lemma 4.2
   (`exists_optimal_map_regular_comparison`), and pass `δ ↓ 0` via:
   - uniform `W₂` convergence (`wasserstein_two_sq_le_two_lintegral_norm_sq_sub`),
   - Wasserstein current stability (`SpaceTimeHWI.Paper.transport_stability.1` & `.2`),
   - mixture entropy `L¹(0, T)` convergence, and
   - strong `L²` convergence of normalized currents `F_δ / √ρ_δ → F̃ / √ρ`.
3. Return to the original Gibbs measure `μ` via Lemma A.6
   (`SpaceTimeHWI.Paper.modified_energy_integral_finite`), reference-measure change, and
   `R_U(q_t, σ) ≥ K D_σ(g_t)`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace Metric MetaMathlibExt
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Transport
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology Distributions BigOperators Interval BoundedContinuousFunction

namespace SpaceTimeHWI.Kinetic

section GaussianPotentialHelpers

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- Standard quadratic Gaussian potential `Ũ(x) = ‖x‖² / 2`. -/
@[expose] noncomputable def stdGaussianPot (x : V) : ℝ := ‖x‖ ^ 2 / 2

private lemma contDiff_stdGaussianPot : ContDiff ℝ ∞ (stdGaussianPot (d := d)) := by
  unfold stdGaussianPot
  exact (contDiff_norm_sq ℝ).div_const 2

private lemma fderiv_stdGaussianPot (x : V) :
    fderiv ℝ (stdGaussianPot (d := d)) x = innerSL ℝ x := by
  have h : HasFDerivAt (fun y : V => ‖y‖ ^ 2 / 2) ((2 : ℝ)⁻¹ • ((2 : ℕ) • innerSL ℝ x)) x := by
    simpa only [div_eq_mul_inv] using ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).mul_const (2 : ℝ)⁻¹
  have hlin : ((2 : ℝ)⁻¹ • ((2 : ℕ) • innerSL ℝ x)) = innerSL ℝ x := by
    ext v
    simp only [smul_apply, smul_eq_mul, two_smul, add_apply]
    ring
  rw [hlin] at h
  exact h.fderiv

private lemma gradient_stdGaussianPot (x : V) :
    gradient (stdGaussianPot (d := d)) x = x := by
  apply ext_inner_right ℝ
  intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, fderiv_stdGaussianPot, innerSL_apply_apply]

private lemma fderiv2_stdGaussianPot (x : V) :
    fderiv ℝ (fderiv ℝ (stdGaussianPot (d := d))) x = innerSL ℝ := by
  have heq : fderiv ℝ (stdGaussianPot (d := d)) = innerSL ℝ := funext fderiv_stdGaussianPot
  rw [heq, (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).hasFDerivAt.fderiv]

private lemma norm_fderiv2_stdGaussianPot_le (x : V) :
    ‖fderiv ℝ (fderiv ℝ (stdGaussianPot (d := d))) x‖ ≤ 1 := by
  rw [fderiv2_stdGaussianPot]
  exact norm_innerSL_le ℝ

private lemma hessian_stdGaussianPot_ge (x v : V) :
    1 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (stdGaussianPot (d := d))) x v v := by
  rw [fderiv2_stdGaussianPot, one_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]

private lemma integrable_exp_neg_stdGaussianPot :
    Integrable (fun x : V => Real.exp (-stdGaussianPot x)) volume := by
  have h := integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 0
  let C : ℝ := (Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d)
  have h_eq : (fun x : V => Real.exp (-stdGaussianPot x)) =
      fun x => C * (‖x‖ ^ 0 * stdGaussianPDFReal x) := by
    funext x
    dsimp [stdGaussianPot, stdGaussianPDFReal, C]
    have hc : ((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d)) ≠ 0 := by positivity
    rw [pow_zero, one_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    congr 1
    ring
  rw [h_eq]
  exact h.const_mul C

private lemma integral_exp_neg_stdGaussianPot :
    (∫ x : V, Real.exp (-stdGaussianPot x)) = (Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d) := by
  have h1 : (∫ x : V, stdGaussianPDFReal x) = 1 := by
    have h := setIntegral_stdGaussian_eq (ι := Fin d) MeasurableSet.univ (fun _ : V => (1 : ℝ))
    simpa [probReal_univ] using h.symm
  let C : ℝ := (Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d)
  have h_eq : (fun x : V => Real.exp (-stdGaussianPot x)) = fun x => C * stdGaussianPDFReal x := by
    funext x
    dsimp [stdGaussianPot, stdGaussianPDFReal, C]
    have hc : C ≠ 0 := by dsimp [C]; positivity
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    congr 1
    ring
  rw [h_eq, integral_const_mul, h1, mul_one]

private lemma div_integral_stdGaussianPot_eq (x : V) :
    Real.exp (-stdGaussianPot x) / (∫ y : V, Real.exp (-stdGaussianPot y)) = stdGaussianPDFReal x := by
  rw [integral_exp_neg_stdGaussianPot]
  dsimp [stdGaussianPot, stdGaussianPDFReal]
  rw [div_eq_mul_inv, mul_comm]
  congr 2
  ring

private lemma gibbsMeasure_stdGaussianPot_eq
    (hZ : Integrable (fun x : V => Real.exp (-stdGaussianPot x)) volume) :
    gibbsMeasure volume stdGaussianPot hZ = stdGaussian V := by
  rw [gibbsMeasure, stdGaussian_eq_withDensity]
  refine withDensity_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [div_integral_stdGaussianPot_eq]

private lemma gibbsMeasure_stdGaussianPot_moment2
    (hZ : Integrable (fun x : V => Real.exp (-stdGaussianPot x)) volume) :
    (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(gibbsMeasure volume stdGaussianPot hZ)) < ⊤ := by
  rw [gibbsMeasure_stdGaussianPot_eq hZ]
  have hv2 : Integrable (fun v : V => ‖v‖ ^ 2) (stdGaussian V) := by
    rw [← integrableOn_univ, integrableOn_stdGaussian_iff MeasurableSet.univ, integrableOn_univ]
    refine (integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 2).congr
      (Eventually.of_forall fun v => ?_)
    simp [smul_eq_mul, mul_comm]
  have hfin := hv2.hasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_mono fun v => ?_) hfin
  rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.eNorm_of_nonneg (sq_nonneg _)]

private lemma integrable_finsetSum {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup β] [NormedSpace ℝ β] {ι : Type*} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finsetSum {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup β] [NormedSpace ℝ β] [CompleteSpace β]
    {ι : Type*} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finsetSum s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

attribute [local instance] phaseVolume_isAddHaarMeasure

private instance pMeasurableAdd : MeasurableAdd P where
  measurable_const_add _ := (continuous_const.add continuous_id).measurable
  measurable_add_const _ := (continuous_id.add continuous_const).measurable

private instance zVolume_isAddHaarMeasure : (volume : Measure Z).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure P)

private lemma stdGaussian_product_hasWeakDivergenceZero {T : ℝ} :
    HasWeakDivergenceZero ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun p : Z =>
        let w : ℝ := stdGaussianPDFReal p.2.1 * stdGaussianPDFReal p.2.2
        (w, (w • p.2.2, -(w • p.2.1)))) := by
  let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
  let J : Z → Z := fun p =>
    let w : ℝ := stdGaussianPDFReal p.2.1 * stdGaussianPDFReal p.2.2
    (w, (w • p.2.2, -(w • p.2.1)))
  have hw_cd : ContDiff ℝ ∞ (fun p : Z => stdGaussianPDFReal p.2.1 * stdGaussianPDFReal p.2.2) :=
    (contDiff_stdGaussianPDFReal.comp (contDiff_fst.comp contDiff_snd)).mul
      (contDiff_stdGaussianPDFReal.comp (contDiff_snd.comp contDiff_snd))
  have hJ_cd : ContDiff ℝ 1 J :=
    (hw_cd.prodMk ((hw_cd.smul (contDiff_snd.comp contDiff_snd)).prodMk
      ((hw_cd.smul (contDiff_fst.comp contDiff_snd)).neg))).of_le (by simp)
  refine ⟨hJ_cd.continuous.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet, fun φ => ?_⟩
  have hφ_diff : Differentiable ℝ (φ : Z → ℝ) := φ.contDiff.differentiable (by simp)
  have hdiv0 : ∀ p : Z, classicalDivPhase J p = 0 := by
    intro p
    let w : Z → ℝ := fun q => stdGaussianPDFReal q.2.1 * stdGaussianPDFReal q.2.2
    have hw_diff : Differentiable ℝ w := (hw_cd.differentiable (by simp))
    have hwt : fderiv ℝ w p (1, (0, 0)) = 0 := by
      have hs : HasDerivAt (fun r : ℝ => (r, p.2)) ((1 : ℝ), ((0 : V), (0 : V))) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hc := (hw_diff p).hasFDerivAt.comp_hasDerivAt p.1 hs
      have hc0 : HasDerivAt (fun r : ℝ => w (r, p.2)) 0 p.1 := hasDerivAt_const p.1 (w p)
      exact hc.unique hc0
    have hwx : ∀ i : Fin d, fderiv ℝ w p (0, (EuclideanSpace.single i (1 : ℝ), 0)) =
        -(w p) * p.2.1 i := by
      intro i
      let e := EuclideanSpace.single i (1 : ℝ)
      have hs1 : HasDerivAt (fun s : ℝ => p.2.1 + s • e) e 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p.2.1
        rw [one_smul] at h
        exact h
      have hs : HasDerivAt (fun s : ℝ => (p.1, (p.2.1 + s • e, p.2.2))) ((0 : ℝ), (e, (0 : V))) 0 :=
        (hasDerivAt_const (0 : ℝ) p.1).prodMk (hs1.prodMk (hasDerivAt_const (0 : ℝ) p.2.2))
      have hp0 : (p.1, (p.2.1 + (0 : ℝ) • e, p.2.2)) = p := by simp
      have hcomp : HasDerivAt (fun s : ℝ => w (p.1, (p.2.1 + s • e, p.2.2)))
          (fderiv ℝ w p ((0 : ℝ), (e, (0 : V)))) 0 := by
        have hd := (hw_diff (p.1, (p.2.1 + (0 : ℝ) • e, p.2.2))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hs
        rwa [hp0] at hd
      have hlin : HasDerivAt (fun s : ℝ => stdGaussianPDFReal (p.2.1 + s • e) * stdGaussianPDFReal p.2.2)
          ((-stdGaussianPDFReal p.2.1 * ⟪p.2.1, e⟫) * stdGaussianPDFReal p.2.2) 0 := by
        have hg : HasDerivAt (fun s : ℝ => stdGaussianPDFReal (p.2.1 + s • e))
            (-stdGaussianPDFReal p.2.1 * ⟪p.2.1, e⟫) 0 := by
          have h1 := ((contDiff_stdGaussianPDFReal.differentiable (by simp)
            (p.2.1 + (0 : ℝ) • e)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hs1
          simp only [zero_smul, add_zero] at h1
          rwa [fderiv_stdGaussianPDFReal_apply] at h1
        simpa using hg.mul_const (stdGaussianPDFReal p.2.2)
      have heq := hcomp.unique hlin
      change fderiv ℝ w p (0, (e, 0)) = _ at heq
      rw [heq, EuclideanSpace.inner_single_right, one_mul]
      simp only [RCLike.conj_to_real]
      dsimp [w]
      ring
    have hwv : ∀ i : Fin d, fderiv ℝ w p (0, (0, EuclideanSpace.single i (1 : ℝ))) =
        -(w p) * p.2.2 i := by
      intro i
      let e := EuclideanSpace.single i (1 : ℝ)
      have hs1 : HasDerivAt (fun s : ℝ => p.2.2 + s • e) e 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p.2.2
        rw [one_smul] at h
        exact h
      have hs : HasDerivAt (fun s : ℝ => (p.1, (p.2.1, p.2.2 + s • e))) ((0 : ℝ), ((0 : V), e)) 0 :=
        (hasDerivAt_const (0 : ℝ) p.1).prodMk ((hasDerivAt_const (0 : ℝ) p.2.1).prodMk hs1)
      have hp0 : (p.1, (p.2.1, p.2.2 + (0 : ℝ) • e)) = p := by simp
      have hcomp : HasDerivAt (fun s : ℝ => w (p.1, (p.2.1, p.2.2 + s • e)))
          (fderiv ℝ w p ((0 : ℝ), ((0 : V), e))) 0 := by
        have hd := (hw_diff (p.1, (p.2.1, p.2.2 + (0 : ℝ) • e))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hs
        rwa [hp0] at hd
      have hlin : HasDerivAt (fun s : ℝ => stdGaussianPDFReal p.2.1 * stdGaussianPDFReal (p.2.2 + s • e))
          (stdGaussianPDFReal p.2.1 * (-stdGaussianPDFReal p.2.2 * ⟪p.2.2, e⟫)) 0 := by
        have hg : HasDerivAt (fun s : ℝ => stdGaussianPDFReal (p.2.2 + s • e))
            (-stdGaussianPDFReal p.2.2 * ⟪p.2.2, e⟫) 0 := by
          have h1 := ((contDiff_stdGaussianPDFReal.differentiable (by simp)
            (p.2.2 + (0 : ℝ) • e)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hs1
          simp only [zero_smul, add_zero] at h1
          rwa [fderiv_stdGaussianPDFReal_apply] at h1
        simpa using hg.const_mul (stdGaussianPDFReal p.2.1)
      have heq := hcomp.unique hlin
      change fderiv ℝ w p (0, (0, e)) = _ at heq
      rw [heq, EuclideanSpace.inner_single_right, one_mul]
      simp only [RCLike.conj_to_real]
      dsimp [w]
      ring
    have hx_deriv : ∀ i : Fin d,
        fderiv ℝ (fun q : Z => (J q).2.1 i) p (0, (EuclideanSpace.single i (1 : ℝ), 0)) =
          (-(w p) * p.2.1 i) * p.2.2 i := by
      intro i
      have heq : (fun q : Z => (J q).2.1 i) = fun q => w q * q.2.2 i := by
        funext q; rfl
      have hd : HasFDerivAt (fun q : Z => w q * q.2.2 i)
          (w p • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ V V |>.comp
              (ContinuousLinearMap.snd ℝ ℝ P))) +
            (p.2.2 i) • fderiv ℝ w p) p := by
        have hp2 : HasFDerivAt (fun q : Z => q.2.2 i)
            ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
              ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ ℝ P))) p :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p
            ((hasFDerivAt_snd).comp p hasFDerivAt_snd)
        exact (hw_diff p).hasFDerivAt.mul hp2
      rw [heq, hd.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      change w p * (0 : V) i + p.2.2 i * fderiv ℝ w p (0, (EuclideanSpace.single i (1 : ℝ), 0)) = _
      rw [PiLp.zero_apply, mul_zero, zero_add, hwx i]
      ring
    have hv_deriv : ∀ i : Fin d,
        fderiv ℝ (fun q : Z => (J q).2.2 i) p (0, (0, EuclideanSpace.single i (1 : ℝ))) =
          ((w p) * p.2.1 i) * p.2.2 i := by
      intro i
      have heq : (fun q : Z => (J q).2.2 i) = fun q => -(w q * q.2.1 i) := by
        funext q; rfl
      have hd : HasFDerivAt (fun q : Z => -(w q * q.2.1 i))
          (-(w p • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp ((ContinuousLinearMap.fst ℝ V V).comp
              (ContinuousLinearMap.snd ℝ ℝ P))) +
            (p.2.1 i) • fderiv ℝ w p)) p := by
        have hp1 : HasFDerivAt (fun q : Z => q.2.1 i)
            ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
              ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ ℝ P))) p :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p
            ((hasFDerivAt_fst).comp p hasFDerivAt_snd)
        exact ((hw_diff p).hasFDerivAt.mul hp1).neg
      rw [heq, hd.fderiv]
      simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      change -(w p * (0 : V) i + p.2.1 i * fderiv ℝ w p (0, (0, EuclideanSpace.single i (1 : ℝ)))) = _
      rw [PiLp.zero_apply, mul_zero, zero_add, hwv i]
      ring
    dsimp [classicalDivPhase]
    have h1 : fderiv ℝ (fun q : Z => (J q).1) p (1, (0, 0)) = 0 := hwt
    simp_rw [h1, zero_add, hx_deriv, hv_deriv, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by ring
  have hout : ∀ p ∉ (Ω : Set Z), fderiv ℝ (φ : Z → ℝ) p (J p) = 0 := by
    intro p hp
    have hev : (φ : Z → ℝ) =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm => hp (φ.tsupport_subset hm)
    simp [hev.fderiv_eq]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  have hJ1 : ContDiff ℝ 1 (fun q : Z => (J q).1) := contDiff_fst.comp hJ_cd
  have hJx : ∀ i : Fin d, ContDiff ℝ 1 (fun q : Z => (J q).2.1 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_fst.comp (contDiff_snd.comp hJ_cd))
  have hJv : ∀ i : Fin d, ContDiff ℝ 1 (fun q : Z => (J q).2.2 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp hJ_cd))
  have hibp : ∀ (c : Z → ℝ) (e : Z), ContDiff ℝ 1 c →
      Integrable (fun p : Z => c p * fderiv ℝ (φ : Z → ℝ) p e) volume ∧
      Integrable (fun p : Z => fderiv ℝ c p e * φ p) volume ∧
      (∫ p : Z, c p * fderiv ℝ (φ : Z → ℝ) p e) = - ∫ p : Z, fderiv ℝ c p e * φ p := by
    intro c e hc
    have hcf : Integrable (fun p : Z => c p * fderiv ℝ (φ : Z → ℝ) p e) volume :=
      (hc.continuous.mul ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        ((φ.hasCompactSupport.fderiv_apply ℝ e).mul_left)
    have hfc : Integrable (fun p : Z => fderiv ℝ c p e * φ p) volume :=
      (((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul φ.contDiff.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_left
    exact ⟨hcf, hfc, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hfc hcf
      ((hc.continuous.mul φ.contDiff.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left)
      (fun p _ => hc.differentiable one_ne_zero p) (fun p _ => hφ_diff p)⟩
  have h1 := hibp _ (1, (0, 0)) hJ1
  have h2 := fun i : Fin d => hibp _ (0, (EuclideanSpace.single i (1 : ℝ), 0)) (hJx i)
  have h3 := fun i : Fin d => hibp _ (0, (0, EuclideanSpace.single i (1 : ℝ))) (hJv i)
  have hexp : (fun p : Z => fderiv ℝ (φ : Z → ℝ) p (J p)) = fun p =>
      (J p).1 * fderiv ℝ (φ : Z → ℝ) p (1, (0, 0)) +
      ∑ i : Fin d, (J p).2.1 i * fderiv ℝ (φ : Z → ℝ) p (0, (EuclideanSpace.single i (1 : ℝ), 0)) +
      ∑ i : Fin d, (J p).2.2 i * fderiv ℝ (φ : Z → ℝ) p (0, (0, EuclideanSpace.single i (1 : ℝ))) := by
    funext p
    have hsum_V : ∀ (s : Finset (Fin d)) (g : Fin d → V) (k : Fin d),
        (∑ i ∈ s, g i) k = ∑ i ∈ s, g i k := by
      intro s g k
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hy : J p = (J p).1 • ((1 : ℝ), ((0 : V), (0 : V))) +
        (∑ i : Fin d, (J p).2.1 i • ((0 : ℝ), (EuclideanSpace.single i (1 : ℝ), (0 : V)))) +
        (∑ i : Fin d, (J p).2.2 i • ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ)))) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · apply Prod.ext
        · ext k
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sum,
            Prod.snd_sum, smul_zero, Finset.sum_const_zero, add_zero, zero_add]
          rw [hsum_V]
          simp [EuclideanSpace.single, PiLp.single_apply]
        · ext k
          simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, smul_zero,
            Finset.sum_const_zero, zero_add]
          rw [hsum_V]
          simp [EuclideanSpace.single, PiLp.single_apply]
    conv_lhs => rw [hy]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
  have hint_sum : ∀ (s : Finset (Fin d)) (g : Fin d → Z → ℝ),
      (∀ i ∈ s, Integrable (g i) volume) → Integrable (fun p : Z => ∑ i ∈ s, g i p) volume := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
  have hint_s2 : Integrable (fun p : Z => ∑ i : Fin d,
      (J p).2.1 i * fderiv ℝ (φ : Z → ℝ) p (0, (EuclideanSpace.single i (1 : ℝ), 0))) volume :=
    hint_sum Finset.univ _ fun i _ => (h2 i).1
  have hint_s3 : Integrable (fun p : Z => ∑ i : Fin d,
      (J p).2.2 i * fderiv ℝ (φ : Z → ℝ) p (0, (0, EuclideanSpace.single i (1 : ℝ)))) volume :=
    hint_sum Finset.univ _ fun i _ => (h3 i).1
  have hint_d2 : Integrable (fun p : Z => ∑ i : Fin d,
      fderiv ℝ (fun q => (J q).2.1 i) p (0, (EuclideanSpace.single i (1 : ℝ), 0)) * φ p) volume :=
    hint_sum Finset.univ _ fun i _ => (h2 i).2.1
  have hint_d3 : Integrable (fun p : Z => ∑ i : Fin d,
      fderiv ℝ (fun q => (J q).2.2 i) p (0, (0, EuclideanSpace.single i (1 : ℝ))) * φ p) volume :=
    hint_sum Finset.univ _ fun i _ => (h3 i).2.1
  have hs12 : Integrable (fun p : Z => (J p).1 * fderiv ℝ (φ : Z → ℝ) p (1, (0, 0)) +
      ∑ i : Fin d, (J p).2.1 i * fderiv ℝ (φ : Z → ℝ) p (0, (EuclideanSpace.single i (1 : ℝ), 0))) volume :=
    h1.1.add hint_s2
  have hd12 : Integrable (fun p : Z => fderiv ℝ (fun q => (J q).1) p (1, (0, 0)) * φ p +
      ∑ i : Fin d, fderiv ℝ (fun q => (J q).2.1 i) p (0, (EuclideanSpace.single i (1 : ℝ), 0)) * φ p) volume :=
    h1.2.1.add hint_d2
  rw [hexp, integral_add hs12 hint_s3, integral_add h1.1 hint_s2,
    integral_finsetSum Finset.univ (fun i _ => (h2 i).1),
    integral_finsetSum Finset.univ (fun i _ => (h3 i).1), h1.2.2,
    Finset.sum_congr rfl fun i _ => (h2 i).2.2,
    Finset.sum_congr rfl fun i _ => (h3 i).2.2]
  simp only [Finset.sum_neg_distrib]
  have hsum : (∫ p : Z, fderiv ℝ (fun q => (J q).1) p (1, (0, 0)) * φ p) +
      (∑ i : Fin d, ∫ p : Z, fderiv ℝ (fun q => (J q).2.1 i) p
        (0, (EuclideanSpace.single i (1 : ℝ), 0)) * φ p) +
      (∑ i : Fin d, ∫ p : Z, fderiv ℝ (fun q => (J q).2.2 i) p
        (0, (0, EuclideanSpace.single i (1 : ℝ))) * φ p) = 0 := by
    rw [← integral_finsetSum Finset.univ (fun i _ => (h2 i).2.1),
      ← integral_finsetSum Finset.univ (fun i _ => (h3 i).2.1),
      ← integral_add h1.2.1 hint_d2, ← integral_add hd12 hint_d3]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun p => ?_)
    have h0 := hdiv0 p
    have hlin_sum : fderiv ℝ (fun q => (J q).1) p (1, (0, 0)) * φ p +
        ∑ i : Fin d, fderiv ℝ (fun q => (J q).2.1 i) p (0, (EuclideanSpace.single i (1 : ℝ), 0)) * φ p +
        ∑ i : Fin d, fderiv ℝ (fun q => (J q).2.2 i) p (0, (0, EuclideanSpace.single i (1 : ℝ))) * φ p =
        classicalDivPhase J p * φ p := by
      dsimp [classicalDivPhase]; simp only [add_mul, Finset.sum_mul]
    have hzero : fderiv ℝ (fun q => (J q).1) p (1, (0, 0)) * φ p +
        ∑ i : Fin d, fderiv ℝ (fun q => (J q).2.1 i) p (0, (EuclideanSpace.single i (1 : ℝ), 0)) * φ p +
        ∑ i : Fin d, fderiv ℝ (fun q => (J q).2.2 i) p (0, (0, EuclideanSpace.single i (1 : ℝ))) * φ p = 0 := by
      rw [hlin_sum, h0, zero_mul]
    exact hzero
  linarith [hsum]

end GaussianPotentialHelpers

section MixtureEntropy

private lemma mul_log_mixture_upper_le {δ r : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) :
    ((1 - δ) * r + δ) * Real.log ((1 - δ) * r + δ) ≤ (1 - δ) * (r * Real.log r) := by
  have hconv := Real.convexOn_mul_log.2 (mem_Ici.mpr hr) (mem_Ici.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    (sub_nonneg.mpr hδ1) hδ0 (by ring : (1 - δ) + δ = 1)
  simpa only [smul_eq_mul, mul_one, Real.log_one, mul_zero, add_zero] using hconv

private lemma mul_log_mixture_lower_le {δ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr : 0 ≤ r) :
    (1 - δ) * (r * Real.log r) + ((1 - δ) * Real.log (1 - δ)) * r + δ * Real.log δ ≤
      ((1 - δ) * r + δ) * Real.log ((1 - δ) * r + δ) := by
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  let a : ℝ := (1 - δ) * r
  have ha : 0 ≤ a := mul_nonneg h1mδ.le hr
  have h_log_b : δ * Real.log δ ≤ δ * Real.log (a + δ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hδ0 (le_add_of_nonneg_left ha)) hδ0.le
  have h_a : a * Real.log a ≤ a * Real.log (a + δ) := by
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · simp [a]
    · have hapos : 0 < a := mul_pos h1mδ hrpos
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hapos (le_add_of_nonneg_right hδ0.le)) hapos.le
  have h_split : a * Real.log a = (1 - δ) * (r * Real.log r) + ((1 - δ) * Real.log (1 - δ)) * r := by
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · simp [a]
    · dsimp [a]
      rw [Real.log_mul h1mδ.ne' hrpos.ne']
      ring
  have h_add : a * Real.log a + δ * Real.log δ ≤ (a + δ) * Real.log (a + δ) := by
    linarith [h_a, h_log_b, show (a + δ) * Real.log (a + δ) = a * Real.log (a + δ) + δ * Real.log (a + δ) by ring]
  simpa [a, h_split] using h_add

/-- Pointwise mixture KL bounds (TeX line 945):
`(1 - δ) Ent(ν | μ_ref) + (1 - δ) log(1 - δ) + δ log δ ≤ Ent((1 - δ)ν + δ μ_ref | μ_ref) ≤ (1 - δ) Ent(ν | μ_ref)`. -/
private lemma klDiv_mixture_bounds {α : Type*} [MeasurableSpace α]
    {μ_ref : Measure α} [IsProbabilityMeasure μ_ref]
    {g : α → ℝ} (hg : AEMeasurable g μ_ref) (hg0 : ∀ᵐ x ∂μ_ref, 0 ≤ g x)
    (hmass : ∫ x, g x ∂μ_ref = 1)
    (hfin : klDiv (μ_ref.withDensity (fun x => ENNReal.ofReal (g x))) μ_ref ≠ ⊤)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let g_δ : α → ℝ := fun x => (1 - δ) * g x + δ
    klDiv (μ_ref.withDensity (fun x => ENNReal.ofReal (g_δ x))) μ_ref ≠ ⊤ ∧
    (1 - δ) * (klDiv (μ_ref.withDensity (fun x => ENNReal.ofReal (g x))) μ_ref).toReal +
        (1 - δ) * Real.log (1 - δ) + δ * Real.log δ ≤
      (klDiv (μ_ref.withDensity (fun x => ENNReal.ofReal (g_δ x))) μ_ref).toReal ∧
    (klDiv (μ_ref.withDensity (fun x => ENNReal.ofReal (g_δ x))) μ_ref).toReal ≤
      (1 - δ) * (klDiv (μ_ref.withDensity (fun x => ENNReal.ofReal (g x))) μ_ref).toReal := by
  intro g_δ
  have hg_int : Integrable g μ_ref := integrable_of_integral_eq_one hmass
  have hglog_int : Integrable (fun x => g x * Real.log (g x)) μ_ref :=
    (klDiv_withDensity_ofReal_ne_top_iff_integrable hg hg0 hmass).mp hfin
  have hgδ_meas : AEMeasurable g_δ μ_ref := (hg.const_mul (1 - δ)).add_const δ
  have hgδ_nn : ∀ᵐ x ∂μ_ref, 0 ≤ g_δ x :=
    hg0.mono fun x hx => by dsimp [g_δ]; nlinarith [sub_pos.mpr hδ1]
  have hgδ_mass : ∫ x, g_δ x ∂μ_ref = 1 := by
    dsimp [g_δ]
    rw [integral_add (hg_int.const_mul (1 - δ)) (integrable_const δ),
      integral_const_mul, hmass, integral_const, probReal_univ, smul_eq_mul, mul_one]
    ring
  have hlower_int : Integrable (fun x =>
      (1 - δ) * (g x * Real.log (g x)) + ((1 - δ) * Real.log (1 - δ)) * g x + δ * Real.log δ) μ_ref :=
    ((hglog_int.const_mul (1 - δ)).add (hg_int.const_mul ((1 - δ) * Real.log (1 - δ)))).add
      (integrable_const (δ * Real.log δ))
  have hupper_int : Integrable (fun x => (1 - δ) * (g x * Real.log (g x))) μ_ref :=
    hglog_int.const_mul (1 - δ)
  have hgδ_log_int : Integrable (fun x => g_δ x * Real.log (g_δ x)) μ_ref := by
    have hmeas : AEStronglyMeasurable (fun x => g_δ x * Real.log (g_δ x)) μ_ref :=
      (Real.continuous_mul_log.measurable.comp_aemeasurable hgδ_meas).aestronglyMeasurable
    have hbd : ∀ᵐ x ∂μ_ref, ‖g_δ x * Real.log (g_δ x)‖ ≤
        ‖(1 - δ) * (g x * Real.log (g x)) + ((1 - δ) * Real.log (1 - δ)) * g x + δ * Real.log δ‖ +
          ‖(1 - δ) * (g x * Real.log (g x))‖ := by
      filter_upwards [hg0] with x hx
      let L : ℝ := (1 - δ) * (g x * Real.log (g x)) + ((1 - δ) * Real.log (1 - δ)) * g x + δ * Real.log δ
      let U : ℝ := (1 - δ) * (g x * Real.log (g x))
      have hl : L ≤ g_δ x * Real.log (g_δ x) := mul_log_mixture_lower_le hδ0 hδ1 hx
      have hu : g_δ x * Real.log (g_δ x) ≤ U := mul_log_mixture_upper_le hδ0.le hδ1.le hx
      change |g_δ x * Real.log (g_δ x)| ≤ |L| + |U|
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le L, abs_nonneg U], by linarith [le_abs_self U, abs_nonneg L]⟩
    exact (hlower_int.norm.add hupper_int.norm).mono' hmeas hbd
  have hfin_δ : klDiv (μ_ref.withDensity (fun x => ENNReal.ofReal (g_δ x))) μ_ref ≠ ⊤ :=
    (klDiv_withDensity_ofReal_ne_top_iff_integrable hgδ_meas hgδ_nn hgδ_mass).mpr hgδ_log_int
  have hkl_eq := toReal_klDiv_withDensity_ofReal hg hg0 hmass hfin
  have hklδ_eq := toReal_klDiv_withDensity_ofReal hgδ_meas hgδ_nn hgδ_mass hfin_δ
  refine ⟨hfin_δ, ?_, ?_⟩
  · rw [hklδ_eq, hkl_eq]
    have hmono := integral_mono_ae hlower_int hgδ_log_int
      (hg0.mono fun x hx => mul_log_mixture_lower_le hδ0 hδ1 hx)
    have h12 : Integrable (fun x =>
        (1 - δ) * (g x * Real.log (g x)) + ((1 - δ) * Real.log (1 - δ)) * g x) μ_ref :=
      (hglog_int.const_mul (1 - δ)).add (hg_int.const_mul ((1 - δ) * Real.log (1 - δ)))
    have hlower_eq : (∫ x, (1 - δ) * (g x * Real.log (g x)) + ((1 - δ) * Real.log (1 - δ)) * g x +
        δ * Real.log δ ∂μ_ref) =
        (1 - δ) * ∫ x, g x * Real.log (g x) ∂μ_ref + (1 - δ) * Real.log (1 - δ) + δ * Real.log δ := by
      have ha1 : (fun x => (1 - δ) * (g x * Real.log (g x)) + ((1 - δ) * Real.log (1 - δ)) * g x +
          δ * Real.log δ) =
          (fun x => (1 - δ) * (g x * Real.log (g x)) + ((1 - δ) * Real.log (1 - δ)) * g x) +
            fun _ => δ * Real.log δ := rfl
      have ha2 : (fun x => (1 - δ) * (g x * Real.log (g x)) + ((1 - δ) * Real.log (1 - δ)) * g x) =
          (fun x => (1 - δ) * (g x * Real.log (g x))) + fun x => ((1 - δ) * Real.log (1 - δ)) * g x := rfl
      rw [integral_add h12 (integrable_const (δ * Real.log δ)),
        integral_add (hglog_int.const_mul (1 - δ)) (hg_int.const_mul ((1 - δ) * Real.log (1 - δ))),
        integral_const_mul, integral_const_mul, hmass, integral_const, probReal_univ, smul_eq_mul,
        mul_one, one_mul]
    linarith [hmono, hlower_eq]
  · rw [hklδ_eq, hkl_eq]
    have hmono := integral_mono_ae hgδ_log_int hupper_int
      (hg0.mono fun x hx => mul_log_mixture_upper_le hδ0.le hδ1.le hx)
    rw [integral_const_mul] at hmono
    exact hmono

end MixtureEntropy

section TargetPotentialIntegrability

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

/-- Lemma A.6 (`modified_energy_integral_finite`) + `klDiv_change_reference`: for any target
`σ ∈ P₂(V)` with finite entropy relative to `μ_X`, `U ∈ L¹(σ)` and `Ent(σ ‖ stdGaussian V) < ∞`,
with the exact reference change identity. -/
private lemma sigma_integrable_potential_and_stdGaussian_kl
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (hμX2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(gibbsMeasure volume U hZ)) < ⊤)
    {K : ℝ} (hK : ∀ x v : V, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    {σ : ProbabilityMeasure V}
    (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    (hσ_ent : klDiv (σ : Measure V) (gibbsMeasure volume U hZ) ≠ ⊤) :
    let μX : Measure V := gibbsMeasure volume U hZ
    Integrable U (σ : Measure V) ∧
    klDiv (σ : Measure V) (stdGaussian V) ≠ ⊤ ∧
    (klDiv (σ : Measure V) μX).toReal - (klDiv (σ : Measure V) (stdGaussian V)).toReal =
      (∫ y : V, (U y - stdGaussianPot y) ∂(σ : Measure V)) +
        Real.log (∫ x : V, Real.exp (-U x)) -
        Real.log (∫ x : V, Real.exp (-stdGaussianPot x)) := by
  intro μX
  have hμX_prob : IsProbabilityMeasure μX := isProbabilityMeasure_gibbsMeasure hZ
  have hμX_sf : SigmaFinite μX := inferInstance
  let μ : Measure P := μX.prod (stdGaussian V)
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hμX_sq : Integrable (fun x : V => ‖x‖ ^ 2) μX := by
    refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
    change (∫⁻ x : V, ‖‖x‖ ^ 2‖ₑ ∂μX) < ⊤
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hμX2
    rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ← ENNReal.rpow_two]
  have hv_sq : Integrable (fun v : V => ‖v‖ ^ 2) (stdGaussian V) := by
    rw [← integrableOn_univ, integrableOn_stdGaussian_iff MeasurableSet.univ, integrableOn_univ]
    refine (integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 2).congr
      (Eventually.of_forall fun v => ?_)
    simp [smul_eq_mul, mul_comm]
  have hμ_sq : Integrable (fun z : P => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) μ :=
    (hμX_sq.comp_fst (stdGaussian V)).add (hv_sq.comp_snd μX)
  have hσ_sq : Integrable (fun y : V => ‖y‖ ^ 2) (σ : Measure V) := by
    refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
    change (∫⁻ y : V, ‖‖y‖ ^ 2‖ₑ ∂(σ : Measure V)) < ⊤
    refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hσ2
    rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ← ENNReal.rpow_two]
  have hσ_ac : (σ : Measure V) ≪ μX := (klDiv_ne_top_iff.mp hσ_ent).1
  let r : V → ℝ := fun x => ((σ : Measure V).rnDeriv μX x).toReal
  have hr_meas : Measurable r := ((σ : Measure V).measurable_rnDeriv μX).ennreal_toReal
  have hr_nn : ∀ x : V, 0 ≤ r x := fun _ => ENNReal.toReal_nonneg
  have hr_wd : μX.withDensity (fun x => ENNReal.ofReal (r x)) = (σ : Measure V) := by
    conv_rhs => rw [← Measure.withDensity_rnDeriv_eq (σ : Measure V) μX hσ_ac]
    refine withDensity_congr_ae ?_
    filter_upwards [(σ : Measure V).rnDeriv_lt_top μX] with x hx
    rw [ENNReal.ofReal_toReal hx.ne]
  let gσ : P → ℝ := fun z => r z.1
  have hgσ_meas : Measurable gσ := hr_meas.comp measurable_fst
  have hν_eq : μ.withDensity (fun z => ENNReal.ofReal (gσ z)) = (σ : Measure V).prod (stdGaussian V) := by
    rw [← hr_wd]
    dsimp [μ, gσ]
    exact (prod_withDensity_left hr_meas.ennreal_ofReal).symm
  have hσ_prod_prob : IsProbabilityMeasure ((σ : Measure V).prod (stdGaussian V)) := inferInstance
  have hgσ_int : Integrable gσ μ := by
    refine ⟨hgσ_meas.aestronglyMeasurable, ?_⟩
    change (∫⁻ z : P, ‖gσ z‖ₑ ∂μ) < ⊤
    have heq : (∫⁻ z : P, ‖gσ z‖ₑ ∂μ) = ((σ : Measure V).prod (stdGaussian V)) univ := by
      calc
        (∫⁻ z : P, ‖gσ z‖ₑ ∂μ) = ∫⁻ z : P, ENNReal.ofReal (gσ z) ∂μ := by
          refine lintegral_congr fun z => ?_
          rw [Real.eNorm_of_nonneg (hr_nn z.1)]
        _ = (μ.withDensity (fun z => ENNReal.ofReal (gσ z))) univ := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        _ = ((σ : Measure V).prod (stdGaussian V)) univ := by rw [hν_eq]
    rw [heq, measure_univ]
    exact ENNReal.one_lt_top
  have hgσ_mass : ∫ z : P, gσ z ∂μ = 1 := by
    dsimp [μ, gσ]
    rw [integral_prod _ (by simpa [μ, gσ] using hgσ_int)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h1 : ENNReal.ofReal (∫ x : V, r x ∂μX) = 1 := by
      have hr_int : Integrable r μX := by
        have h0 := hgσ_int.integral_prod_left
        dsimp only [gσ] at h0
        simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h0
      rw [ofReal_integral_eq_lintegral_ofReal hr_int (Eventually.of_forall hr_nn)]
      calc
        ∫⁻ x : V, ENNReal.ofReal (r x) ∂μX =
            (μX.withDensity (fun x => ENNReal.ofReal (r x))) univ := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        _ = (σ : Measure V) univ := by rw [hr_wd]
        _ = 1 := measure_univ
    rw [← ENNReal.toReal_ofReal (integral_nonneg hr_nn), h1, ENNReal.toReal_one]
  have hν_sq : Integrable (fun z : P => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      (μ.withDensity (fun z => ENNReal.ofReal (gσ z))) := by
    rw [hν_eq]
    exact (hσ_sq.comp_fst (stdGaussian V)).add (hv_sq.comp_snd (σ : Measure V))
  have hkl_prod_ne : klDiv (μ.withDensity (fun z => ENNReal.ofReal (gσ z))) μ ≠ ⊤ := by
    rw [hν_eq]
    dsimp only [μ]
    rw [klDiv_prod_eq_fst_add]
    have hfst : ((σ : Measure V).prod (stdGaussian V)).fst = (σ : Measure V) := Measure.fst_prod
    rw [hfst, klDiv_self, add_zero]
    exact hσ_ent
  obtain ⟨c, C₀, hc, _, hE_x⟩ :=
    exists_coercive_quadratic_correction_of_hessian_lower_bound (hU.of_le (by simp)) hK
  have hE : ∀ z : P, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 := fun z => by
    linarith [hE_x z.1]
  have hmod_lt := SpaceTimeHWI.Paper.modified_energy_integral_finite U hU hK hZ c C₀ hc hE gσ
    hμ_sq hgσ_meas.aemeasurable (Eventually.of_forall fun _ => hr_nn _) hgσ_mass hν_sq hkl_prod_ne
  change (∫⁻ z : P, ENNReal.ofReal (U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
    ∂(μ.withDensity fun z => ENNReal.ofReal (gσ z))) < ⊤ at hmod_lt
  rw [hν_eq] at hmod_lt
  have hmod_int : Integrable (fun z : P => U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
      ((σ : Measure V).prod (stdGaussian V)) := by
    have hcont : Continuous (fun z : P => U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2) :=
      ((hU.continuous.comp continuous_fst).add (continuous_const.mul (continuous_norm.pow 2 |>.comp continuous_fst))).add
        continuous_const |>.add (continuous_const.mul (continuous_norm.pow 2 |>.comp continuous_snd))
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    change (∫⁻ z : P, ‖U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2‖ₑ
      ∂((σ : Measure V).prod (stdGaussian V))) < ⊤
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hmod_lt
    have hnn : 0 ≤ U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 := by
      linarith [hE z, sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
    rw [Real.eNorm_of_nonneg hnn]
  have hU_prod_int : Integrable (fun z : P => U z.1) ((σ : Measure V).prod (stdGaussian V)) := by
    have hrest : Integrable (fun z : P => c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
        ((σ : Measure V).prod (stdGaussian V)) :=
      (((hσ_sq.comp_fst (stdGaussian V)).const_mul c).add (integrable_const C₀)).add
        ((hv_sq.comp_snd (σ : Measure V)).const_mul (1 / 2))
    refine (hmod_int.sub hrest).congr (Eventually.of_forall fun z => ?_)
    dsimp only [Pi.sub_apply]
    ring
  have hU_σ_int : Integrable U (σ : Measure V) := by
    have hcomp := hU_prod_int.integral_prod_left
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hcomp
  let hZ_tilde := integrable_exp_neg_stdGaussianPot (d := d)
  let μ_tilde : Measure V := gibbsMeasure volume stdGaussianPot hZ_tilde
  have hμ_tilde_prob : IsProbabilityMeasure μ_tilde := isProbabilityMeasure_gibbsMeasure hZ_tilde
  have h_ref_ac1 : μ_tilde ≪ μX :=
    (gibbsMeasure_absolutelyContinuous hZ_tilde).trans (absolutelyContinuous_gibbsMeasure hZ)
  have h_ref_ac2 : (σ : Measure V) ≪ μ_tilde :=
    hσ_ac.trans (gibbsMeasure_absolutelyContinuous hZ) |>.trans
      (absolutelyContinuous_gibbsMeasure hZ_tilde)
  have hrn_eq : llr μ_tilde μX =ᵐ[volume] fun y : V =>
      U y - stdGaussianPot y + Real.log (∫ x : V, Real.exp (-U x)) -
        Real.log (∫ x : V, Real.exp (-stdGaussianPot x)) := by
    have hrn_num := toReal_rnDeriv_gibbsMeasure hZ_tilde (μ := (volume : Measure V))
    have hrn_den := toReal_rnDeriv_gibbsMeasure hZ (μ := (volume : Measure V))
    have h_mul_ae := Measure.rnDeriv_mul_rnDeriv h_ref_ac1 (κ := (volume : Measure V))
    filter_upwards [hrn_num, hrn_den, h_mul_ae, Measure.rnDeriv_lt_top μ_tilde volume,
      Measure.rnDeriv_lt_top μX volume] with y h1 h2 h_mul _ _
    have hdiv_toReal : (μ_tilde.rnDeriv μX y).toReal =
        (μ_tilde.rnDeriv volume y).toReal / (μX.rnDeriv volume y).toReal := by
      have hr1 : (μ_tilde.rnDeriv volume y).toReal =
          (μ_tilde.rnDeriv μX y).toReal * (μX.rnDeriv volume y).toReal := by
        simp only [Pi.mul_apply] at h_mul
        rw [← h_mul, ENNReal.toReal_mul]
      have hne : (μX.rnDeriv volume y).toReal ≠ 0 := by
        rw [h2]
        exact (gibbs_density_pos hZ y).ne'
      exact (eq_div_iff hne).mpr hr1.symm
    change Real.log ((μ_tilde.rnDeriv μX y).toReal) = _
    rw [hdiv_toReal, h1, h2]
    have hZU_pos : 0 < ∫ x : V, Real.exp (-U x) := gibbs_partition_pos hZ
    have hZt_pos : 0 < ∫ x : V, Real.exp (-stdGaussianPot x) := gibbs_partition_pos hZ_tilde
    have hrhs_pos : 0 < (Real.exp (-stdGaussianPot y) / ∫ x : V, Real.exp (-stdGaussianPot x)) /
        (Real.exp (-U y) / ∫ x : V, Real.exp (-U x)) := by
      positivity
    have hlog_eq : (Real.exp (-stdGaussianPot y) / ∫ x : V, Real.exp (-stdGaussianPot x)) /
        (Real.exp (-U y) / ∫ x : V, Real.exp (-U x)) =
        Real.exp (U y - stdGaussianPot y) *
          ((∫ x : V, Real.exp (-U x)) / (∫ x : V, Real.exp (-stdGaussianPot x))) := by
      rw [sub_eq_add_neg, Real.exp_add]
      have hexpU : Real.exp (U y) = (Real.exp (-U y))⁻¹ := by
        rw [← Real.exp_neg]; ring_nf
      rw [hexpU]
      field_simp
    rw [hlog_eq, Real.log_mul (Real.exp_pos _).ne' (div_pos hZU_pos hZt_pos).ne',
      Real.log_exp, Real.log_div hZU_pos.ne' hZt_pos.ne']
    ring
  have hrn_ae_σ : llr μ_tilde μX =ᵐ[(σ : Measure V)] fun y : V =>
      U y - stdGaussianPot y + Real.log (∫ x : V, Real.exp (-U x)) -
        Real.log (∫ x : V, Real.exp (-stdGaussianPot x)) :=
    (hσ_ac.trans (gibbsMeasure_absolutelyContinuous hZ)).ae_le hrn_eq
  have h_tilde_pot_int : Integrable (fun y : V => stdGaussianPot y) (σ : Measure V) := by
    simpa [stdGaussianPot] using hσ_sq.div_const 2
  have h_diff_int : Integrable (fun y : V =>
      U y - stdGaussianPot y + Real.log (∫ x : V, Real.exp (-U x)) -
        Real.log (∫ x : V, Real.exp (-stdGaussianPot x))) (σ : Measure V) :=
    ((hU_σ_int.sub h_tilde_pot_int).add (integrable_const _)).sub (integrable_const _)
  have href_int : Integrable (llr μ_tilde μX) (σ : Measure V) := h_diff_int.congr hrn_ae_σ.symm
  obtain ⟨hkl_std_ne, hkl_diff⟩ :=
    klDiv_change_reference h_ref_ac2 h_ref_ac1 hσ_ent href_int
  have heq_std : (stdGaussian V : Measure V) = μ_tilde := (gibbsMeasure_stdGaussianPot_eq hZ_tilde).symm
  have hint_lhs : Integrable (fun y : V => U y - stdGaussianPot y) (σ : Measure V) :=
    hU_σ_int.sub h_tilde_pot_int
  have hint_l2 : Integrable (fun y : V => U y - stdGaussianPot y + Real.log (∫ x : V, Real.exp (-U x)))
      (σ : Measure V) := hint_lhs.add (integrable_const _)
  have heq_int : (∫ a : V, U a - stdGaussianPot a + Real.log (∫ x : V, Real.exp (-U x)) -
        Real.log (∫ x : V, Real.exp (-stdGaussianPot x)) ∂(σ : Measure V)) =
      (∫ y : V, (U y - stdGaussianPot y) ∂(σ : Measure V)) +
        Real.log (∫ x : V, Real.exp (-U x)) - Real.log (∫ x : V, Real.exp (-stdGaussianPot x)) := by
    calc _ = (∫ y : V, U y - stdGaussianPot y + Real.log (∫ x : V, Real.exp (-U x)) ∂(σ : Measure V)) -
          ∫ _ : V, Real.log (∫ x : V, Real.exp (-stdGaussianPot x)) ∂(σ : Measure V) :=
          integral_sub hint_l2 (integrable_const _)
      _ = ((∫ y : V, (U y - stdGaussianPot y) ∂(σ : Measure V)) +
          ∫ _ : V, Real.log (∫ x : V, Real.exp (-U x)) ∂(σ : Measure V)) -
          ∫ _ : V, Real.log (∫ x : V, Real.exp (-stdGaussianPot x)) ∂(σ : Measure V) := by
          rw [integral_add hint_lhs (integrable_const _)]
      _ = _ := by simp [probReal_univ]
  rw [integral_congr_ae hrn_ae_σ, heq_int] at hkl_diff
  refine ⟨hU_σ_int, ?_, ?_⟩
  · simpa [heq_std] using hkl_std_ne
  · simpa [heq_std] using hkl_diff

end TargetPotentialIntegrability

section SmoothPerturbationCurrent

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- For a smooth compact perturbation `g = δ + f` with `w(x, v) = (exp(-U x)/Z_U) φ(v)` and
density `ρ(t, x, v) = w(x, v) (δ + f(t, x, v))`, the spatial Wasserstein current using
`smoothPerturbVel δ f` equals the phase-space integral `∫ ⟪z.2, z.1 - T_t z.1⟫ dν_t`. -/
private lemma regular_comparison_wasserstein_current_eq {T : ℝ} (hT : 0 ≤ T) {U : V → ℝ}
    (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {δ : ℝ} (hδ : 0 < δ) {f : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, 0 ≤ f p)
    {R : ℝ} (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f p = 0)
    (μ_spatial : C(Icc 0 T, ProbabilityMeasure V))
    (hμ_gibbs : ∀ t : Icc 0 T, (μ_spatial t : Measure V) =
      (gibbsMeasure volume U hZ).withDensity (fun x => ENNReal.ofReal (smoothPerturbMarginal δ f t.1 x)))
    (t : Icc 0 T) (ν_t : Measure P)
    (hν_t : ν_t = volume.withDensity (fun z : P => ENNReal.ofReal
      (((Real.exp (-U z.1) / ∫ y : V, Real.exp (-U y)) * stdGaussianPDFReal z.2) *
        (δ + f (t.1, z)))))
    (T_t : V → V) (hT_meas : Measurable T_t)
    (hT_int : Integrable (fun x : V => ‖x - T_t x‖) (μ_spatial t : Measure V)) :
    (∫ x : V, ⟪smoothPerturbVel δ f (t.1, x), x - T_t x⟫ ∂(μ_spatial t : Measure V)) =
      ∫ z : P, ⟪z.2, z.1 - T_t z.1⟫ ∂ν_t := by
  let μX : Measure V := gibbsMeasure volume U hZ
  have : IsProbabilityMeasure μX := isProbabilityMeasure_gibbsMeasure hZ
  have : IsProbabilityMeasure (μX.prod (stdGaussian V)) := inferInstance
  have hW0 : ContDiff ℝ ∞ (fun _ : Z => (0 : V)) := contDiff_const
  have hcd := smoothPerturb_contDiff hU hδ hf hf0 hW0 (fun p hp => ⟨hsupp p hp, rfl⟩)
  obtain ⟨hq_ge, ⟨M_f, _, hf_le, _⟩, _⟩ :=
    smoothPerturb_support_and_bounds hT hδ hf hf0 (fun p hp => ⟨hsupp p hp, rfl⟩)
  let q_t : V → ℝ := smoothPerturbMarginal δ f t.1
  have hq_meas : Measurable q_t :=
    (hcd.1.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hq_nn : ∀ x : V, 0 ≤ q_t x := fun x => (lt_of_lt_of_le hδ (hq_ge t.1 x)).le
  have hnorm_μX : Integrable (fun x : V => ‖x - T_t x‖) μX := by
    have hmul_int : Integrable (fun x : V => q_t x * ‖x - T_t x‖) μX := by
      have h0 : Integrable (fun x : V => ‖x - T_t x‖)
          (μX.withDensity (fun x => ENNReal.ofReal (q_t x))) := by
        simpa only [μX, q_t, ← hμ_gibbs t] using hT_int
      rw [integrable_withDensity_iff_integrable_smul₀' hq_meas.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h0
      refine h0.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul]
    refine (hmul_int.div_const δ).mono'
      ((measurable_id.sub hT_meas).norm.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    have hnorm_nn : 0 ≤ ‖x - T_t x‖ := norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnorm_nn, le_div_iff₀ hδ, mul_comm (q_t x)]
    exact mul_le_mul_of_nonneg_left (hq_ge t.1 x) hnorm_nn
  have hv_norm_std : Integrable (fun v : V => ‖v‖) (stdGaussian V) := by
    rw [← integrableOn_univ, integrableOn_stdGaussian_iff MeasurableSet.univ, integrableOn_univ]
    refine (integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 1).congr
      (Eventually.of_forall fun v => ?_)
    simp [smul_eq_mul, mul_comm]
  let C_g : ℝ := δ + M_f
  have hg_bd : ∀ z : P, 0 ≤ δ + f (t.1, z) ∧ δ + f (t.1, z) ≤ C_g := fun z =>
    ⟨add_nonneg hδ.le (hf0 _), by have := hf_le t.1 t.2 z; dsimp [C_g]; linarith⟩
  have hg_t_m : Measurable (fun z : P => δ + f (t.1, z)) :=
    (continuous_const.add (hf.continuous.comp (continuous_const.prodMk continuous_id))).measurable
  have hν_gibbs : ν_t = (μX.prod (stdGaussian V)).withDensity
      (fun z : P => ENNReal.ofReal (δ + f (t.1, z))) := by
    rw [hν_t, gibbs_prod_stdGaussian_eq_withDensity U hZ,
      ← withDensity_mul _ (contDiff_gibbs_phase_density U hU).continuous.measurable.ennreal_ofReal
        hg_t_m.ennreal_ofReal]
    refine withDensity_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [Pi.mul_apply]
    have hw_nn : 0 ≤ (Real.exp (-U z.1) / ∫ y : V, Real.exp (-U y)) * stdGaussianPDFReal z.2 :=
      (gibbs_phase_density_pos U hZ z).le
    rw [← ENNReal.ofReal_mul hw_nn]
  have hint_prod : Integrable (fun z : P => (δ + f (t.1, z)) * ⟪z.2, z.1 - T_t z.1⟫)
      (μX.prod (stdGaussian V)) := by
    have hmeas : AEStronglyMeasurable (fun z : P => (δ + f (t.1, z)) * ⟪z.2, z.1 - T_t z.1⟫)
        (μX.prod (stdGaussian V)) := by
      have hdiff : Measurable (fun z : P => z.1 - T_t z.1) :=
        measurable_fst.sub (hT_meas.comp measurable_fst)
      exact (hg_t_m.mul (continuous_inner.measurable.comp (measurable_snd.prodMk hdiff))).aestronglyMeasurable
    have hdom : Integrable (fun z : P => C_g * (‖z.1 - T_t z.1‖ * ‖z.2‖))
        (μX.prod (stdGaussian V)) :=
      ((hnorm_μX.mul_prod hv_norm_std).const_mul C_g)
    refine hdom.mono' hmeas (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_bd z).1]
    have h1 := (hg_bd z).2
    have h2 : |⟪z.2, z.1 - T_t z.1⟫| ≤ ‖z.1 - T_t z.1‖ * ‖z.2‖ := by
      simpa [mul_comm] using abs_real_inner_le_norm z.2 (z.1 - T_t z.1)
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hRHS_eq : (∫ z : P, ⟪z.2, z.1 - T_t z.1⟫ ∂ν_t) =
      ∫ z : P, (δ + f (t.1, z)) * ⟪z.2, z.1 - T_t z.1⟫ ∂(μX.prod (stdGaussian V)) := by
    rw [hν_gibbs, integral_withDensity_eq_integral_toReal_smul₀
      hg_t_m.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hg_bd z).1, smul_eq_mul]
  have hv_zero : ∫ v : V, v ∂(stdGaussian V) = 0 := by
    have hv_id : Integrable (fun v : V => v) (stdGaussian V) :=
      hv_norm_std.mono' continuous_id.aestronglyMeasurable
        (Eventually.of_forall fun _ => le_rfl)
    apply ext_inner_right ℝ
    intro w
    calc ⟪∫ v : V, v ∂(stdGaussian V), w⟫
        = ⟪w, ∫ v : V, v ∂(stdGaussian V)⟫ := real_inner_comm _ _
      _ = ∫ v : V, ⟪w, v⟫ ∂(stdGaussian V) := (integral_inner hv_id w).symm
      _ = ⟪0, w⟫ := by
          rw [← setIntegral_univ, setIntegral_stdGaussian_eq MeasurableSet.univ,
            setIntegral_univ]
          have hcomm : (∫ x : V, stdGaussianPDFReal x • ⟪w, x⟫) =
              ∫ v : V, stdGaussianPDFReal v • ⟪v, w⟫ :=
            integral_congr_ae (Eventually.of_forall fun v => by dsimp only; rw [real_inner_comm w v])
          rw [hcomm]
          have hfun : (fun v : V => stdGaussianPDFReal v • ⟪v, w⟫) =
              fun v => -(fderiv ℝ (stdGaussianPDFReal (ι := Fin d)) v w) := by
            funext v
            rw [fderiv_stdGaussianPDFReal_apply, smul_eq_mul]
            ring
          rw [hfun]
          -- `stdGaussianPDFReal` is even, so `v ↦ v` has zero Gaussian integral: `(-v)` preserves `stdGaussian V`.
          have h_even : ∫ v : V, -(stdGaussianPDFReal v * ⟪v, w⟫) = ∫ v : V, stdGaussianPDFReal v * ⟪v, w⟫ := by
            have hmp : ∫ v : V, stdGaussianPDFReal (-v) * ⟪-v, w⟫ =
                ∫ v : V, stdGaussianPDFReal v * ⟪v, w⟫ := by
              conv_rhs => rw [← ((volume : Measure V).measurePreserving_neg).map_eq]
              exact (integral_map measurable_neg.aemeasurable
                ((contDiff_stdGaussianPDFReal.continuous.mul
                  (continuous_inner.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)).symm
            rw [← hmp]
            refine integral_congr_ae (Eventually.of_forall fun v => ?_)
            dsimp only
            have h_ev : stdGaussianPDFReal (-v) = stdGaussianPDFReal v := by
              simp [stdGaussianPDFReal]
            rw [h_ev, inner_neg_left]
            ring
          have h_neg : (∫ v : V, -(stdGaussianPDFReal v * ⟪v, w⟫)) =
              - ∫ v : V, stdGaussianPDFReal v * ⟪v, w⟫ := integral_neg _
          have hint_lin : Integrable (fun v : V => stdGaussianPDFReal v * ⟪v, w⟫) volume := by
            have h0 : Integrable (fun v : V => stdGaussianPDFReal v * (‖v‖ * ‖w‖)) volume := by
              have h1 := (integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 1).const_mul ‖w‖
              refine h1.congr (Eventually.of_forall fun v => ?_)
              dsimp only
              rw [pow_one]
              ring
            refine h0.mono'
              (contDiff_stdGaussianPDFReal.continuous.mul
                (continuous_inner.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
              (Eventually.of_forall fun v => ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdGaussianPDFReal_nonneg v)]
            exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v w) (stdGaussianPDFReal_nonneg v)
          have heq0 : (∫ v : V, stdGaussianPDFReal v * ⟪v, w⟫) = 0 := by linarith
          have hrew : (fun v : V => -(fderiv ℝ (stdGaussianPDFReal (ι := Fin d)) v w)) =
              fun v => stdGaussianPDFReal v * ⟪v, w⟫ := by
            funext v
            rw [fderiv_stdGaussianPDFReal_apply]
            ring
          rw [hrew, heq0, inner_zero_left]
  rw [hRHS_eq, integral_prod _ hint_prod, hμ_gibbs t,
    integral_withDensity_eq_integral_toReal_smul₀ hq_meas.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul, ← real_inner_smul_left]
  have hq_pos : 0 < q_t x := lt_of_lt_of_le hδ (hq_ge t.1 x)
  have hj_eq : q_t x • smoothPerturbVel δ f (t.1, x) =
      ∫ v : V, (δ + f (t.1, (x, v))) • v ∂(stdGaussian V) := by
    have hsm : q_t x • smoothPerturbVel δ f (t.1, x) = smoothPerturbCurrent f t.1 x := by
      dsimp [smoothPerturbVel]
      rw [smul_smul, mul_inv_cancel₀ hq_pos.ne', one_smul]
    rw [hsm]
    have hf_v_int : Integrable (fun v : V => f (t.1, (x, v)) • v) (stdGaussian V) :=
      (hv_norm_std.const_mul M_f).mono'
        ((hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).smul
          continuous_id).aestronglyMeasurable
        (Eventually.of_forall fun v => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
          exact mul_le_mul_of_nonneg_right (hf_le t.1 t.2 (x, v)) (norm_nonneg _))
    have hδ_v_int : Integrable (fun v : V => δ • v) (stdGaussian V) :=
      (hv_norm_std.const_mul |δ|).mono'
        ((continuous_const (y := δ)).smul continuous_id).aestronglyMeasurable
        (Eventually.of_forall fun v => by
          rw [norm_smul, Real.norm_eq_abs])
    dsimp [smoothPerturbCurrent]
    simp_rw [add_smul]
    rw [integral_add hδ_v_int hf_v_int, integral_smul, hv_zero, smul_zero, zero_add]
  rw [hj_eq]
  have hj_int : Integrable (fun v : V => (δ + f (t.1, (x, v))) • v) (stdGaussian V) := by
    refine (hv_norm_std.const_mul C_g).mono'
      (((continuous_const.add (hf.continuous.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).smul
          continuous_id).aestronglyMeasurable)
      (Eventually.of_forall fun v => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg_bd (x, v)).1]
    exact mul_le_mul_of_nonneg_right (hg_bd (x, v)).2 (norm_nonneg _)
  calc ⟪∫ v : V, (δ + f (t.1, (x, v))) • v ∂(stdGaussian V), x - T_t x⟫
      = ⟪x - T_t x, ∫ v : V, (δ + f (t.1, (x, v))) • v ∂(stdGaussian V)⟫ := real_inner_comm _ _
    _ = ∫ v : V, ⟪x - T_t x, (δ + f (t.1, (x, v))) • v⟫ ∂(stdGaussian V) := (integral_inner hj_int (x - T_t x)).symm
    _ = ∫ y : V, (δ + f (t.1, x, y)) * ⟪y, x - T_t x⟫ ∂(stdGaussian V) := by
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        dsimp only
        rw [real_inner_smul_right, real_inner_comm (x - T_t x) v]

end SmoothPerturbationCurrent

section ApproximationHelpers

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "P2" => WithLp 2 (V × V)
local notation "Z" => ℝ × P

/-- Pushing forward a Lebesgue density measure to `WithLp 2 (V × V)` preserves volume. -/
private lemma map_toLp_withDensity_eq (r : P → ℝ) (hm : Measurable r) :
    (volume.withDensity (fun z => ENNReal.ofReal (r z))).map (WithLp.toLp 2) =
      (volume : Measure P2).withDensity (fun w => ENNReal.ofReal (r (WithLp.ofLp w))) := by
  have heLp : Continuous (WithLp.toLp 2 : P → P2) := (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous
  have hofLp : Continuous (WithLp.ofLp : P2 → P) := (WithLp.prodContinuousLinearEquiv 2 ℝ V V).continuous
  have hvol : (Measure.map (WithLp.toLp 2 : P → P2) volume : Measure P2) = volume :=
    (WithLp.volume_preserving_toLp V V).map_eq
  rw [← hvol]
  refine Measure.ext fun s hs => ?_
  have hm_f : Measurable (s.indicator (fun w : P2 => ENNReal.ofReal (r (WithLp.ofLp w)))) :=
    (ENNReal.measurable_ofReal.comp (hm.comp hofLp.measurable)).indicator hs
  rw [Measure.map_apply heLp.measurable hs, withDensity_apply _ (hs.preimage heLp.measurable),
    withDensity_apply _ hs, ← lintegral_indicator (hs.preimage heLp.measurable),
    ← lintegral_indicator hs, lintegral_map hm_f heLp.measurable]
  refine lintegral_congr fun z => ?_
  by_cases hz : WithLp.toLp 2 z ∈ s <;> simp [hz]

/-- Pointwise a.e. vanishing of `F` on `{ρ = 0}` and `L²` membership of `(√ρ)⁻¹ • F_tilde`
for `F_tilde p = F p + ρ p • (p.2.1 - gradient U p.2.1)`. -/
private lemma compact_comparison_F_tilde_L2 {T : ℝ} (_hT : 0 < T) {U : V → ℝ}
    (hU : ContDiff ℝ ∞ U)
    {ρ : Z → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ p : Z, 0 ≤ ρ p)
    {F : Z → V} (hF_cd : ContDiff ℝ ∞ F) {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → ρ p = 0 ∧ F p = 0)
    (haction : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)) < ⊤) :
    let F_tilde : Z → V := fun p => F p + ρ p • (p.2.1 - gradient U p.2.1)
    let G : Z → V := fun p => (Real.sqrt (ρ p))⁻¹ • F_tilde p
    let ν_tprod : Measure Z := (volume.restrict (Ioo 0 T)).prod volume
    (∀ᵐ p ∂ν_tprod, ρ p = 0 → F p = 0) ∧
    (∀ p : Z, p.2 ∉ closedBall (0 : P) R → F_tilde p = 0) ∧
    MemLp G 2 ν_tprod ∧
    Integrable (fun p : Z => ‖(Real.sqrt (ρ p))⁻¹ • F p‖ ^ 2) ν_tprod ∧
    Integrable (fun p : Z => ‖G p‖ ^ 2) ν_tprod := by
  intro F_tilde G ν_tprod
  have hzero_ae : ∀ᵐ p ∂ν_tprod, ρ p = 0 → F p = 0 := by
    have hset_eq : (Ioo 0 T ×ˢ (univ : Set P) : Set Z) = (Ioo 0 T) ×ˢ (univ : Set P) := rfl
    have hact_prod : (∫⁻ p : Z, (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p) ∂ν_tprod) < ⊤ := by
      rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at haction
      exact haction
    have h_ae_lt := ae_lt_top
      (((measurable_coe_nnreal_ennreal.comp hF_cd.continuous.measurable.nnNorm).pow_const 2).div
        (ENNReal.measurable_ofReal.comp hρ_cd.continuous.measurable)) hact_prod.ne
    filter_upwards [h_ae_lt] with p hp hρ0
    dsimp only [Function.comp_def, Pi.div_apply] at hp
    by_contra hFne
    rw [hρ0, ENNReal.ofReal_zero] at hp
    have hpos : (‖F p‖₊ : ℝ≥0∞) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr (nnNorm_pos.mpr hFne).ne')
    rw [ENNReal.div_zero hpos] at hp
    exact lt_irrefl ⊤ hp
  have hF_tilde_supp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → F_tilde p = 0 := by
    intro p hp
    dsimp [F_tilde]
    rw [(hsupp p hp).1, (hsupp p hp).2, zero_smul, add_zero]
  have hG1_int : Integrable (fun p : Z => ‖(Real.sqrt (ρ p))⁻¹ • F p‖ ^ 2) ν_tprod := by
    have hmeas : AEStronglyMeasurable (fun p : Z => ‖(Real.sqrt (ρ p))⁻¹ • F p‖ ^ 2) ν_tprod := by
      have hm1 : Measurable (fun p : Z => (Real.sqrt (ρ p))⁻¹ • F p) :=
        ((Real.continuous_sqrt.comp hρ_cd.continuous).measurable.inv).smul hF_cd.continuous.measurable
      exact (hm1.norm.pow_const 2).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    change (∫⁻ p : Z, ‖‖(Real.sqrt (ρ p))⁻¹ • F p‖ ^ 2‖ₑ ∂ν_tprod) < ⊤
    have hpt : ∀ p : Z, ‖‖(Real.sqrt (ρ p))⁻¹ • F p‖ ^ 2‖ₑ ≤
        (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p) := by
      intro p
      rw [Real.eNorm_of_nonneg (sq_nonneg _)]
      by_cases hρp : ρ p = 0
      · rw [hρp, Real.sqrt_zero, inv_zero, zero_smul, norm_zero, zero_pow two_ne_zero,
          ENNReal.ofReal_zero]
        exact bot_le
      · have hρ_pos : 0 < ρ p := lt_of_le_of_ne (hρ_nn p) (Ne.symm hρp)
        have hsq_eq : ‖(Real.sqrt (ρ p))⁻¹ • F p‖ ^ 2 = ‖F p‖ ^ 2 / ρ p := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
            mul_pow, inv_pow, Real.sq_sqrt hρ_pos.le, inv_mul_eq_div]
        rw [hsq_eq, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
          ENNReal.ofReal_div_of_pos hρ_pos, ENNReal.ofReal_pow (norm_nonneg _)]
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at haction
    exact haction
  have hgrad_cd : ContDiff ℝ ∞ (gradient U) :=
    (InnerProductSpace.toDual ℝ V).symm.contDiff.comp ((contDiff_infty_iff_fderiv.mp hU).2)
  have hG2_int : Integrable (fun p : Z => ‖Real.sqrt (ρ p) • (p.2.1 - gradient U p.2.1)‖ ^ 2) ν_tprod := by
    let R₀ : ℝ := max R 0
    have hcomp_V : IsCompact (closedBall (0 : V) R₀) := isCompact_closedBall 0 R₀
    have hcomp_P : IsCompact (closedBall (0 : P) R₀) := isCompact_closedBall 0 R₀
    have hcomp_Z : IsCompact (Icc 0 T ×ˢ closedBall (0 : P) R₀) := isCompact_Icc.prod hcomp_P
    obtain ⟨M_ρ, hM_ρ⟩ := hcomp_Z.bddAbove_image hρ_cd.continuous.continuousOn
    obtain ⟨M_g, hM_g⟩ := hcomp_V.bddAbove_image hgrad_cd.continuous.norm.continuousOn
    let B : ℝ := max M_ρ 0 * (R₀ + max M_g 0) ^ 2
    have hB_nn : 0 ≤ B := by positivity
    let S : Set Z := Ioo 0 T ×ˢ closedBall (0 : P) R₀
    have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_closedBall
    have hS_fin : ν_tprod S < ⊤ := by
      dsimp only [ν_tprod, S]
      rw [Measure.prod_prod, Measure.restrict_apply_self]
      exact ENNReal.mul_lt_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
        measure_closedBall_lt_top
    have hdom : Integrable (S.indicator fun _ : Z => B) ν_tprod :=
      (integrable_indicator_iff hS_meas).mpr (integrableOn_const hS_fin.ne)
    have hmeas : AEStronglyMeasurable (fun p : Z => ‖Real.sqrt (ρ p) • (p.2.1 - gradient U p.2.1)‖ ^ 2)
        ν_tprod :=
      (((Real.continuous_sqrt.comp hρ_cd.continuous).smul
        ((continuous_fst.comp continuous_snd).sub
          (hgrad_cd.continuous.comp (continuous_fst.comp continuous_snd)))).norm.pow 2).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    have h_ae_time : ∀ᵐ p : Z ∂ν_tprod, p.1 ∈ Ioo 0 T := by
      change ν_tprod {p : Z | p.1 ∉ Ioo 0 T} = 0
      have hset : {p : Z | p.1 ∉ Ioo 0 T} = (Ioo 0 T)ᶜ ×ˢ (univ : Set P) := by ext p; simp
      rw [hset, Measure.prod_prod, Measure.restrict_apply' measurableSet_Ioo, compl_inter_self,
        measure_empty, zero_mul]
    filter_upwards [h_ae_time] with p hp_t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hρ_nn p)]
    by_cases hpR : p.2 ∈ closedBall (0 : P) R₀
    · have hpS : p ∈ S := ⟨hp_t, hpR⟩
      rw [Set.indicator_of_mem hpS]
      have hρ_le : ρ p ≤ max M_ρ 0 :=
        (hM_ρ ⟨p, ⟨Ioo_subset_Icc_self hp_t, hpR⟩, rfl⟩).trans (le_max_left _ _)
      have hx_le : ‖p.2.1‖ ≤ R₀ := (norm_fst_le p.2).trans (mem_closedBall_zero_iff.mp hpR)
      have hg_le : ‖gradient U p.2.1‖ ≤ max M_g 0 :=
        (hM_g ⟨p.2.1, mem_closedBall_zero_iff.mpr hx_le, rfl⟩).trans (le_max_left _ _)
      have hdiff_le : ‖p.2.1 - gradient U p.2.1‖ ≤ R₀ + max M_g 0 :=
        (norm_sub_le _ _).trans (add_le_add hx_le hg_le)
      exact mul_le_mul hρ_le
        (pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2) (sq_nonneg _) (by positivity)
    · have hpR' : p.2 ∉ closedBall (0 : P) R := fun h => hpR (closedBall_subset_closedBall (le_max_left _ _) h)
      rw [(hsupp p hpR').1, zero_mul]
      exact Set.indicator_nonneg (fun _ _ => hB_nn) p
  have hG_eq : (fun p : Z => G p) =ᵐ[ν_tprod]
      fun p : Z => (Real.sqrt (ρ p))⁻¹ • F p + Real.sqrt (ρ p) • (p.2.1 - gradient U p.2.1) := by
    filter_upwards [hzero_ae] with p hp0
    dsimp [G, F_tilde]
    by_cases hρp : ρ p = 0
    · simp [hp0 hρp, hρp]
    · have hρ_pos : 0 < ρ p := lt_of_le_of_ne (hρ_nn p) (Ne.symm hρp)
      have hsqrt_mul : (Real.sqrt (ρ p))⁻¹ * ρ p = Real.sqrt (ρ p) := by
        rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hρ_pos).ne', Real.mul_self_sqrt hρ_pos.le]
      rw [smul_add, smul_smul, hsqrt_mul]
  have hG1_mem : MemLp (fun p : Z => (Real.sqrt (ρ p))⁻¹ • F p) 2 ν_tprod :=
    (memLp_two_iff_integrable_sq_norm
      ((((Real.continuous_sqrt.comp hρ_cd.continuous).measurable.inv).smul
        hF_cd.continuous.measurable).aestronglyMeasurable)).mpr hG1_int
  have hG2_mem : MemLp (fun p : Z => Real.sqrt (ρ p) • (p.2.1 - gradient U p.2.1)) 2 ν_tprod :=
    (memLp_two_iff_integrable_sq_norm
      (((Real.continuous_sqrt.comp hρ_cd.continuous).smul
        ((continuous_fst.comp continuous_snd).sub
          (hgrad_cd.continuous.comp (continuous_fst.comp continuous_snd)))).aestronglyMeasurable)).mpr hG2_int
  have hG_mem : MemLp G 2 ν_tprod := (hG1_mem.add hG2_mem).ae_eq hG_eq.symm
  have hG_int : Integrable (fun p : Z => ‖G p‖ ^ 2) ν_tprod :=
    (memLp_two_iff_integrable_sq_norm hG_mem.aestronglyMeasurable).mp hG_mem
  exact ⟨hzero_ae, hF_tilde_supp, hG_mem, hG1_int, hG_int⟩

private lemma hasWeakDivergenceZero_mix {T : ℝ}
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U)
    {ρ : Z → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    {F : Z → V} (hF_cd : ContDiff ℝ ∞ F)
    (hdiv : HasWeakDivergenceZero ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun p : Z => (ρ p, (ρ p • p.2.2, -(ρ p • gradient U p.2.1) + F p))))
    {δ : ℝ} :
    let w_tilde : P → ℝ := fun z => stdGaussianPDFReal z.1 * stdGaussianPDFReal z.2
    let F_tilde : Z → V := fun p => F p + ρ p • (p.2.1 - gradient U p.2.1)
    let f_δ : Z → ℝ := fun p => (1 - δ) * (ρ p / w_tilde p.2)
    let W_δ : Z → V := fun p => (1 - δ) • ((w_tilde p.2)⁻¹ • F_tilde p)
    HasWeakDivergenceZero ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun p : Z =>
        let u : V → ℝ := fun y => Real.exp (-stdGaussianPot y) / ∫ z : V, Real.exp (-stdGaussianPot z)
        let ρ_δ : ℝ := (u p.2.1 * stdGaussianPDFReal p.2.2) * (δ + f_δ p)
        let F_δ : V := (u p.2.1 * stdGaussianPDFReal p.2.2) • W_δ p
        (ρ_δ, (ρ_δ • p.2.2, -(ρ_δ • gradient stdGaussianPot p.2.1) + F_δ))) := by
  intro w_tilde F_tilde f_δ W_δ
  let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
  let J_eq : Z → Z := fun p => (w_tilde p.2, (w_tilde p.2 • p.2.2, -(w_tilde p.2 • p.2.1)))
  let J_orig : Z → Z := fun p => (ρ p, (ρ p • p.2.2, -(ρ p • gradient U p.2.1) + F p))
  let J_δ : Z → Z := fun p =>
    let u : V → ℝ := fun y => Real.exp (-stdGaussianPot y) / ∫ z : V, Real.exp (-stdGaussianPot z)
    let ρ_δ : ℝ := (u p.2.1 * stdGaussianPDFReal p.2.2) * (δ + f_δ p)
    let F_δ : V := (u p.2.1 * stdGaussianPDFReal p.2.2) • W_δ p
    (ρ_δ, (ρ_δ • p.2.2, -(ρ_δ • gradient stdGaussianPot p.2.1) + F_δ))
  have hw_pos : ∀ z : P, 0 < w_tilde z := fun z => by dsimp [w_tilde, stdGaussianPDFReal]; positivity
  have hJ_comb : ∀ p : Z, J_δ p = δ • J_eq p + (1 - δ) • J_orig p := by
    intro p
    have hu_eq : Real.exp (-stdGaussianPot p.2.1) / (∫ z : V, Real.exp (-stdGaussianPot z)) =
        stdGaussianPDFReal p.2.1 := div_integral_stdGaussianPot_eq p.2.1
    have hgrad_eq : gradient stdGaussianPot p.2.1 = p.2.1 := gradient_stdGaussianPot p.2.1
    have hne : w_tilde p.2 ≠ 0 := (hw_pos p.2).ne'
    have hρ_eq : (stdGaussianPDFReal p.2.1 * stdGaussianPDFReal p.2.2) * (δ + f_δ p) =
        δ * w_tilde p.2 + (1 - δ) * ρ p := by
      dsimp [f_δ]
      change w_tilde p.2 * (δ + (1 - δ) * (ρ p / w_tilde p.2)) = _
      have hsub : w_tilde p.2 * ((1 - δ) * (ρ p / w_tilde p.2)) = (1 - δ) * ρ p := by
        field_simp [hne]
      rw [mul_add, hsub, mul_comm (w_tilde p.2) δ]
    have hF_eq : w_tilde p.2 • W_δ p = (1 - δ) • F_tilde p := by
      dsimp [W_δ]
      rw [smul_comm (w_tilde p.2) (1 - δ), smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    dsimp [J_δ, J_eq, J_orig]
    rw [hu_eq, hgrad_eq]
    change (w_tilde p.2 * (δ + f_δ p), (w_tilde p.2 * (δ + f_δ p)) • p.2.2,
      -((w_tilde p.2 * (δ + f_δ p)) • p.2.1) + w_tilde p.2 • W_δ p) = _
    rw [hρ_eq, hF_eq]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · simp only [add_smul, smul_smul]
      · dsimp [F_tilde]
        simp only [add_smul, smul_add, smul_neg, neg_add, smul_smul, smul_sub]
        abel
  have hJ_eq_cont : Continuous J_eq := by
    have hw_c : Continuous (fun p : Z => w_tilde p.2) :=
      (contDiff_stdGaussianPDFReal.continuous.comp (continuous_fst.comp continuous_snd)).mul
        (contDiff_stdGaussianPDFReal.continuous.comp (continuous_snd.comp continuous_snd))
    exact hw_c.prodMk ((hw_c.smul (continuous_snd.comp continuous_snd)).prodMk
      (hw_c.smul (continuous_fst.comp continuous_snd)).neg)
  have hJ_orig_cont : Continuous J_orig := by
    have hg_c : Continuous (gradient U) :=
      ((InnerProductSpace.toDual ℝ V).symm.continuous.comp
        ((contDiff_infty_iff_fderiv.mp hU).2.continuous))
    exact hρ_cd.continuous.prodMk ((hρ_cd.continuous.smul (continuous_snd.comp continuous_snd)).prodMk
      (((hρ_cd.continuous.smul (hg_c.comp (continuous_fst.comp continuous_snd))).neg).add hF_cd.continuous))
  have hJ_δ_cont : Continuous J_δ :=
    (((continuous_const (y := δ)).smul hJ_eq_cont).add
      ((continuous_const (y := 1 - δ)).smul hJ_orig_cont)).congr fun p => (hJ_comb p).symm
  refine ⟨hJ_δ_cont.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet, fun φ => ?_⟩
  have hdiv_eq := stdGaussian_product_hasWeakDivergenceZero (d := d) (T := T)
  have h1 : Integrable (fun p : Z => fderiv ℝ (φ : Z → ℝ) p (J_eq p)) volume :=
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply hJ_eq_cont).integrable_of_hasCompactSupport
      ((φ.hasCompactSupport.fderiv ℝ).mono fun p => mt fun h0 => by
        dsimp only; rw [h0, zero_apply])
  have h2 : Integrable (fun p : Z => fderiv ℝ (φ : Z → ℝ) p (J_orig p)) volume :=
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply hJ_orig_cont).integrable_of_hasCompactSupport
      ((φ.hasCompactSupport.fderiv ℝ).mono fun p => mt fun h0 => by
        dsimp only; rw [h0, zero_apply])
  have hweak_eq : ∫ p in (Ω : Set Z), fderiv ℝ (φ : Z → ℝ) p (J_eq p) = 0 := hdiv_eq.2 φ
  have hweak_orig : ∫ p in (Ω : Set Z), fderiv ℝ (φ : Z → ℝ) p (J_orig p) = 0 := hdiv.2 φ
  have hcomb : (fun p : Z => fderiv ℝ (φ : Z → ℝ) p (J_δ p)) = fun p =>
      δ * fderiv ℝ (φ : Z → ℝ) p (J_eq p) + (1 - δ) * fderiv ℝ (φ : Z → ℝ) p (J_orig p) := by
    funext p
    rw [hJ_comb p, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hcomb, integral_add (h1.const_mul δ |>.integrableOn) (h2.const_mul (1 - δ) |>.integrableOn),
    integral_const_mul, integral_const_mul, hweak_eq, hweak_orig, mul_zero, mul_zero, add_zero]

private lemma integrable_norm_sq_phase_prod_stdGaussian :
    Integrable (fun z : P => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ((stdGaussian V).prod (stdGaussian V)) := by
  have hv2 : Integrable (fun v : V => ‖v‖ ^ 2) (stdGaussian V) := by
    rw [← integrableOn_univ, integrableOn_stdGaussian_iff MeasurableSet.univ, integrableOn_univ]
    refine (integrable_pow_norm_mul_stdGaussianPDFReal (d := d) 2).congr
      (Eventually.of_forall fun v => ?_)
    simp [smul_eq_mul, mul_comm]
  exact (hv2.comp_fst (stdGaussian V)).add (hv2.comp_snd (stdGaussian V))

private lemma compact_comparison_w2_bounds {T : ℝ} (_hT : 0 < T)
    {ρ : Z → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ p : Z, 0 ≤ ρ p)
    {R : ℝ} (hρ_supp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → ρ p = 0)
    (hmass : ∀ t ∈ Icc 0 T, (∫ z : P, ρ (t, z)) = 1)
    (ν : C(Icc 0 T, ProbabilityMeasure P))
    (hν : ∀ t : Icc 0 T, (ν t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ (t.1, z)))) :
    let δ_n : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
    let w_tilde : P → ℝ := fun z => stdGaussianPDFReal z.1 * stdGaussianPDFReal z.2
    let ρ_n : ℕ → Z → ℝ := fun n p => δ_n n * w_tilde p.2 + (1 - δ_n n) * ρ p
    ∃ (ν_n : ℕ → C(Icc 0 T, ProbabilityMeasure P)),
      (∀ n (t : Icc 0 T), (ν_n n t : Measure P) =
        volume.withDensity (fun z => ENNReal.ofReal (ρ_n n (t.1, z)))) ∧
      (∃ M_2 : ℝ, 0 ≤ M_2 ∧
        (∀ t : Icc 0 T, ∫ z : P, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ∂(ν t : Measure P) ≤ M_2) ∧
        (∀ n (t : Icc 0 T), ∫ z : P, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ∂(ν_n n t : Measure P) ≤ M_2)) ∧
      (∀ n (t : Icc 0 T), (∫⁻ w : P2, ‖w‖ₑ ^ (2 : ℝ) ∂((ν_n n t).map (WithLp.toLp 2) : Measure P2)) < ⊤) ∧
      (∀ t : Icc 0 T, (∫⁻ w : P2, ‖w‖ₑ ^ (2 : ℝ) ∂((ν t).map (WithLp.toLp 2) : Measure P2)) < ⊤) ∧
      (∀ n (t : Icc 0 T), Tendsto (fun s : Icc 0 T =>
        wasserstein 2 ((ν_n n s).map (WithLp.toLp 2)) ((ν_n n t).map (WithLp.toLp 2))) (𝓝 t) (𝓝 0)) ∧
      (∀ t : Icc 0 T, Tendsto (fun s : Icc 0 T =>
        wasserstein 2 ((ν s).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2))) (𝓝 t) (𝓝 0)) ∧
      Tendsto (fun n => ⨆ t : Icc 0 T,
        wasserstein 2 ((ν_n n t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2))) atTop (𝓝 0) := by
  intro δ_n w_tilde ρ_n
  have hw_cont : Continuous w_tilde :=
    (contDiff_stdGaussianPDFReal.continuous.comp continuous_fst).mul
      (contDiff_stdGaussianPDFReal.continuous.comp continuous_snd)
  have hw_nn : ∀ z : P, 0 ≤ w_tilde z := fun z =>
    mul_nonneg (stdGaussianPDFReal_nonneg _) (stdGaussianPDFReal_nonneg _)
  have hw_int : Integrable w_tilde volume := by
    have h1 : Integrable (stdGaussianPDFReal (ι := Fin d)) volume :=
      MetaMathlibExt.integrable_stdGaussianPDFReal
    rw [Measure.volume_eq_prod]
    exact h1.mul_prod h1
  have hw_mass : (∫ z : P, w_tilde z) = 1 := by
    have h1 : (∫ x : V, stdGaussianPDFReal x) = 1 := by
      have h := setIntegral_stdGaussian_eq (ι := Fin d) MeasurableSet.univ (fun _ : V => (1 : ℝ))
      simpa [probReal_univ] using h.symm
    change ∫ z : V × V, stdGaussianPDFReal z.1 * stdGaussianPDFReal z.2 = 1
    rw [Measure.volume_eq_prod, integral_prod_mul, h1, mul_one]
  have hρ_n_nn : ∀ n p, 0 ≤ ρ_n n p := fun n p => by
    dsimp [ρ_n]
    have hδ0 : 0 ≤ δ_n n := by positivity
    have hδ1 : δ_n n ≤ 1 := by
      dsimp [δ_n]
      rw [inv_le_one₀ (by positivity)]
      linarith
    exact add_nonneg (mul_nonneg hδ0 (hw_nn _)) (mul_nonneg (sub_nonneg.mpr hδ1) (hρ_nn p))
  have hρ_n_mass : ∀ n (t : Icc 0 T), (∫ z : P, ρ_n n (t.1, z)) = 1 := by
    intro n t
    have hρt_int : Integrable (fun z : P => ρ (t.1, z)) volume := by
      have hm_t : Measurable (fun z : P => ρ (t.1, z)) :=
        (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      have h0 : Integrable (fun _ : P => (1 : ℝ)) (ν t : Measure P) := integrable_const 1
      rw [hν t, integrable_withDensity_iff_integrable_smul₀' hm_t.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h0
      refine h0.congr (Eventually.of_forall fun z => ?_)
      simp [ENNReal.toReal_ofReal (hρ_nn (t.1, z))]
    dsimp [ρ_n]
    rw [integral_add (hw_int.const_mul (δ_n n)) (hρt_int.const_mul (1 - δ_n n)),
      integral_const_mul, integral_const_mul, hw_mass, hmass t.1 t.2]
    ring
  have hρ_n_prob : ∀ n (t : Icc 0 T),
      IsProbabilityMeasure (volume.withDensity (fun z : P => ENNReal.ofReal (ρ_n n (t.1, z)))) := by
    intro n t
    exact isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall fun z => hρ_n_nn n (t.1, z))
      (hρ_n_mass n t)
  let R₀ : ℝ := max R 0
  have hcomp_Z : IsCompact (Icc 0 T ×ˢ closedBall (0 : P) R₀) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R₀)
  obtain ⟨M_ρ, hM_ρ⟩ := hcomp_Z.bddAbove_image hρ_cd.continuous.continuousOn
  have hρ_bdd : ∀ (t : Icc 0 T) (z : P), ρ (t.1, z) ≤ max M_ρ 0 := by
    intro t z
    by_cases hz : z ∈ closedBall (0 : P) R₀
    · exact (hM_ρ ⟨(t.1, z), ⟨t.2, hz⟩, rfl⟩).trans (le_max_left _ _)
    · have hz' : z ∉ closedBall (0 : P) R := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
      rw [hρ_supp (t.1, z) hz']
      exact le_max_right _ _
  let ν_n_fun : ℕ → Icc 0 T → ProbabilityMeasure P := fun n t =>
    ⟨volume.withDensity (fun z : P => ENNReal.ofReal (ρ_n n (t.1, z))), hρ_n_prob n t⟩
  have hν_n_cont : ∀ n : ℕ, Continuous (ν_n_fun n) := by
    intro n
    rw [continuous_iff_continuousAt]
    intro t
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun b => ?_
    have h_eq : ∀ s : Icc 0 T,
        (∫ z : P, b z ∂(ν_n_fun n s : Measure P)) =
          ∫ z : P, ρ_n n (s.1, z) * b z := by
      intro s
      have hm_s : Measurable (fun z : P => ρ_n n (s.1, z)) :=
        ((continuous_const.mul hw_cont).add
          (continuous_const.mul (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)))).measurable
      change (∫ z : P, b z ∂(volume.withDensity (fun z => ENNReal.ofReal (ρ_n n (s.1, z))))) = _
      rw [integral_withDensity_eq_integral_toReal_smul₀ hm_s.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hρ_n_nn n (s.1, z)), smul_eq_mul]
    simp_rw [h_eq]
    obtain ⟨C_b, hC_b⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : P, ‖b z‖ ≤ C :=
      ⟨max (‖b‖) 0, le_max_right _ _, fun z => (b.norm_coe_le_norm z).trans (le_max_left _ _)⟩
    have hdom_int : Integrable (fun z : P => (δ_n n * w_tilde z + max M_ρ 0 *
        ((closedBall (0 : P) R₀).indicator (fun _ => (1 : ℝ)) z)) * C_b) volume := by
      have hind_int : Integrable ((closedBall (0 : P) R₀).indicator (fun _ : P => (1 : ℝ))) volume :=
        (integrable_indicator_iff measurableSet_closedBall).mpr
          (integrableOn_const (measure_closedBall_lt_top (x := (0 : P)) (r := R₀)).ne)
      exact ((hw_int.const_mul (δ_n n)).add (hind_int.const_mul (max M_ρ 0))).mul_const C_b
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z : P => (δ_n n * w_tilde z + max M_ρ 0 *
        ((closedBall (0 : P) R₀).indicator (fun _ => (1 : ℝ)) z)) * C_b)
      (Eventually.of_forall fun (s : Icc 0 T) => (((continuous_const.mul hw_cont).add
        (continuous_const.mul (hρ_cd.continuous.comp
          (continuous_const.prodMk continuous_id : Continuous fun z : P => (s.1, z))))).mul
          b.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun s => Eventually.of_forall fun z => ?_)
      hdom_int
      (Eventually.of_forall fun z => ?_)
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hρ_n_nn n (s.1, z))]
      have hbd1 : ρ_n n (s.1, z) ≤ δ_n n * w_tilde z + max M_ρ 0 *
          ((closedBall (0 : P) R₀).indicator (fun _ => (1 : ℝ)) z) := by
        dsimp [ρ_n]
        refine add_le_add le_rfl ?_
        by_cases hz : z ∈ closedBall (0 : P) R₀
        · rw [Set.indicator_of_mem hz, mul_one]
          have h1m : 1 - δ_n n ≤ 1 := by linarith [show 0 ≤ δ_n n by positivity]
          have hnn : 0 ≤ ρ (s.1, z) := hρ_nn (s.1, z)
          calc (1 - δ_n n) * ρ (s.1, z) ≤ 1 * ρ (s.1, z) := mul_le_mul_of_nonneg_right h1m hnn
            _ = ρ (s.1, z) := one_mul _
            _ ≤ max M_ρ 0 := hρ_bdd s z
        · have hz' : z ∉ closedBall (0 : P) R := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
          rw [hρ_supp (s.1, z) hz', mul_zero, Set.indicator_of_notMem hz, mul_zero]
      exact mul_le_mul hbd1 (hC_b.2 z) (norm_nonneg _)
        (add_nonneg (mul_nonneg (by dsimp [δ_n]; positivity) (by dsimp [w_tilde, stdGaussianPDFReal]; positivity))
          (mul_nonneg (le_max_right _ _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)))
    · have hc : Continuous (fun s : Icc 0 T => ρ_n n (s.1, z) * b z) := by
        change Continuous fun s : Icc 0 T => (δ_n n * w_tilde z + (1 - δ_n n) * ρ (s.1, z)) * b z
        exact ((continuous_const.add (continuous_const.mul
          (hρ_cd.continuous.comp (continuous_subtype_val.prodMk continuous_const)))).mul
            continuous_const)
      exact hc.continuousAt.tendsto
  let ν_n : ℕ → C(Icc 0 T, ProbabilityMeasure P) := fun n => ⟨ν_n_fun n, hν_n_cont n⟩
  have hν_n_eq : ∀ n (t : Icc 0 T), (ν_n n t : Measure P) =
      volume.withDensity (fun z => ENNReal.ofReal (ρ_n n (t.1, z))) := fun _ _ => rfl
  let M_w : ℝ := ∫ z : P, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ∂((stdGaussian V).prod (stdGaussian V))
  have hM_w_nn : 0 ≤ M_w := integral_nonneg fun z => by positivity
  let M_2 : ℝ := M_w + 2 * R₀ ^ 2
  have hM_2_nn : 0 ≤ M_2 := by positivity
  have hw_eq_prod : (volume.withDensity (fun z : P => ENNReal.ofReal (w_tilde z))) =
      (stdGaussian V).prod (stdGaussian V) := by
    rw [stdGaussian_eq_withDensity, prod_withDensity₀
      measurable_stdGaussianPDFReal.aemeasurable.ennreal_ofReal
      measurable_stdGaussianPDFReal.aemeasurable.ennreal_ofReal,
      ← Measure.volume_eq_prod]
    refine withDensity_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [Pi.mul_apply, w_tilde]
    exact ENNReal.ofReal_mul (stdGaussianPDFReal_nonneg _)
  have hmom_bound_ρ : ∀ t : Icc 0 T,
      (∫ z : P, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ∂(ν t : Measure P)) ≤ 2 * R₀ ^ 2 := by
    intro t
    have hm_t : Measurable (fun z : P => ρ (t.1, z)) :=
      (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    rw [hν t, integral_withDensity_eq_integral_toReal_smul₀ hm_t.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hrew : (fun z : P => (ENNReal.ofReal (ρ (t.1, z))).toReal • (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) =
        fun z => ρ (t.1, z) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
      funext z; rw [ENNReal.toReal_ofReal (hρ_nn _), smul_eq_mul]
    rw [hrew]
    have hρt_int : Integrable (fun z : P => ρ (t.1, z)) volume := by
      have h0 : Integrable (fun _ : P => (1 : ℝ)) (ν t : Measure P) := integrable_const 1
      rw [hν t, integrable_withDensity_iff_integrable_smul₀' hm_t.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h0
      exact h0.congr (Eventually.of_forall fun z => by
        simp [ENNReal.toReal_ofReal (hρ_nn _), smul_eq_mul])
    have hpt : ∀ z : P, ρ (t.1, z) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≤ ρ (t.1, z) * (2 * R₀ ^ 2) := by
      intro z
      by_cases hz : z ∈ closedBall (0 : P) R₀
      · have hz1 : ‖z.1‖ ≤ R₀ := (norm_fst_le z).trans (mem_closedBall_zero_iff.mp hz)
        have hz2 : ‖z.2‖ ≤ R₀ := (norm_snd_le z).trans (mem_closedBall_zero_iff.mp hz)
        refine mul_le_mul_of_nonneg_left ?_ (hρ_nn _)
        nlinarith [sq_le_sq' (by linarith [norm_nonneg z.1]) hz1,
          sq_le_sq' (by linarith [norm_nonneg z.2]) hz2]
      · have hz' : z ∉ closedBall (0 : P) R := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
        rw [hρ_supp (t.1, z) hz', zero_mul, zero_mul]
    have hl_int : Integrable (fun z : P => ρ (t.1, z) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) volume := by
      refine (hρt_int.mul_const (2 * R₀ ^ 2)).mono'
        ((hm_t.mul ((continuous_norm.pow 2).comp continuous_fst |>.add
          ((continuous_norm.pow 2).comp continuous_snd)).measurable).aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρ_nn _) (by positivity))]
      exact hpt z
    calc ∫ z : P, ρ (t.1, z) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
        ≤ ∫ z : P, ρ (t.1, z) * (2 * R₀ ^ 2) :=
          integral_mono hl_int (hρt_int.mul_const _) hpt
      _ = 2 * R₀ ^ 2 := by rw [integral_mul_const, hmass t.1 t.2, one_mul]
  have hmom_bound_n : ∀ n (t : Icc 0 T),
      (∫ z : P, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ∂(ν_n n t : Measure P)) ≤ M_2 := by
    intro n t
    have hm_n : Measurable (fun z : P => ρ_n n (t.1, z)) :=
      ((continuous_const.mul hw_cont).add
        (continuous_const.mul (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)))).measurable
    rw [hν_n_eq n t, integral_withDensity_eq_integral_toReal_smul₀ hm_n.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hrew : (fun z : P => (ENNReal.ofReal (ρ_n n (t.1, z))).toReal • (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) =
        fun z => δ_n n * (w_tilde z * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) +
          (1 - δ_n n) * (ρ (t.1, z) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := by
      funext z
      rw [ENNReal.toReal_ofReal (hρ_n_nn n _), smul_eq_mul]
      dsimp [ρ_n]
      ring
    rw [hrew]
    have hw_sq_int : Integrable (fun z : P => w_tilde z * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) volume := by
      have h0 := integrable_norm_sq_phase_prod_stdGaussian (d := d)
      rw [← hw_eq_prod, integrable_withDensity_iff_integrable_smul₀'
        hw_cont.measurable.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h0
      exact h0.congr (Eventually.of_forall fun z => by
        simp [ENNReal.toReal_ofReal (hw_nn z), smul_eq_mul])
    have hw_sq_eq : (∫ z : P, w_tilde z * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) = M_w := by
      dsimp [M_w]
      rw [← hw_eq_prod, integral_withDensity_eq_integral_toReal_smul₀
        hw_cont.measurable.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp [ENNReal.toReal_ofReal (hw_nn z), smul_eq_mul]
    have hρ_sq_int : Integrable (fun z : P => ρ (t.1, z) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) volume := by
      have h0 : Integrable (fun z : P => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) (ν t : Measure P) := by
        have hm_t : Measurable (fun z : P => ρ (t.1, z)) :=
          (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
        rw [hν t, integrable_withDensity_iff_integrable_smul₀' hm_t.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        have hρt_int : Integrable (fun z : P => ρ (t.1, z)) volume := by
          have h1 : Integrable (fun _ : P => (1 : ℝ)) (ν t : Measure P) := integrable_const 1
          rw [hν t, integrable_withDensity_iff_integrable_smul₀' hm_t.ennreal_ofReal.aemeasurable
            (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
          exact h1.congr (Eventually.of_forall fun z => by
            simp [ENNReal.toReal_ofReal (hρ_nn _), smul_eq_mul])
        refine (hρt_int.mul_const (2 * R₀ ^ 2)).mono'
          ((hm_t.ennreal_ofReal.ennreal_toReal.aemeasurable.aestronglyMeasurable).smul
            ((continuous_norm.pow 2).comp continuous_fst |>.add
              ((continuous_norm.pow 2).comp continuous_snd)).aestronglyMeasurable)
          (Eventually.of_forall fun z => ?_)
        rw [smul_eq_mul, ENNReal.toReal_ofReal (hρ_nn _),
          Real.norm_of_nonneg (mul_nonneg (hρ_nn _) (by positivity))]
        by_cases hz : z ∈ closedBall (0 : P) R₀
        · refine mul_le_mul_of_nonneg_left ?_ (hρ_nn _)
          have hz1 : ‖z.1‖ ≤ R₀ := (norm_fst_le z).trans (mem_closedBall_zero_iff.mp hz)
          have hz2 : ‖z.2‖ ≤ R₀ := (norm_snd_le z).trans (mem_closedBall_zero_iff.mp hz)
          nlinarith [sq_le_sq' (by linarith [norm_nonneg z.1]) hz1,
            sq_le_sq' (by linarith [norm_nonneg z.2]) hz2]
        · have hz' : z ∉ closedBall (0 : P) R := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
          rw [hρ_supp (t.1, z) hz', zero_mul, zero_mul]
      have hm_t : Measurable (fun z : P => ρ (t.1, z)) :=
        (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      rw [hν t, integrable_withDensity_iff_integrable_smul₀' hm_t.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h0
      exact h0.congr (Eventually.of_forall fun z => by
        simp [ENNReal.toReal_ofReal (hρ_nn _), smul_eq_mul])
    have hρ_sq_eq : (∫ z : P, ρ (t.1, z) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) =
        ∫ z : P, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ∂(ν t : Measure P) := by
      have hm_t : Measurable (fun z : P => ρ (t.1, z)) :=
        (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      rw [hν t, integral_withDensity_eq_integral_toReal_smul₀ hm_t.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp [ENNReal.toReal_ofReal (hρ_nn _), smul_eq_mul]
    rw [integral_add (hw_sq_int.const_mul (δ_n n)) (hρ_sq_int.const_mul (1 - δ_n n)),
      integral_const_mul, integral_const_mul, hw_sq_eq, hρ_sq_eq]
    have hδ0 : 0 ≤ δ_n n := by positivity
    have hδ1 : δ_n n ≤ 1 := by
      dsimp [δ_n]
      rw [inv_le_one₀ (by positivity)]
      linarith
    have h1 := mul_le_mul_of_nonneg_left hδ1 hM_w_nn
    have h2 : (1 - δ_n n) * (∫ z : P, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ∂(ν t : Measure P)) ≤ 2 * R₀ ^ 2 := by
      have hsub1 : 1 - δ_n n ≤ 1 := by linarith
      calc (1 - δ_n n) * (∫ z : P, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ∂(ν t : Measure P))
          ≤ 1 * (2 * R₀ ^ 2) := mul_le_mul hsub1 (hmom_bound_ρ t)
            (integral_nonneg fun z => by positivity) zero_le_one
        _ = 2 * R₀ ^ 2 := one_mul _
    dsimp [M_2]
    linarith [h1, h2]
  have hmom_fin_of_le : ∀ (η : ProbabilityMeasure P),
      (∫ z : P, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ∂(η : Measure P)) ≤ M_2 →
      (∃ _ : Integrable (fun z : P => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) (η : Measure P), True) →
      (∫⁻ w : P2, ‖w‖ₑ ^ (2 : ℝ) ∂((η.map (WithLp.toLp 2)) : Measure P2)) < ⊤ := by
    intro η _ ⟨hint, _⟩
    have htoLp : Measurable (WithLp.toLp 2 : P → P2) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous.measurable
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map (by fun_prop) htoLp]
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hint.hasFiniteIntegral
    rw [eNorm_two_withLp_prod (WithLp.toLp 2 z)]
    change ‖z.1‖ₑ ^ (2 : ℝ) + ‖z.2‖ₑ ^ (2 : ℝ) ≤ ‖‖z.1‖ ^ 2 + ‖z.2‖ ^ 2‖ₑ
    rw [Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ofReal_norm, ENNReal.rpow_two, ENNReal.rpow_two]
  -- Continuity in `W₂` via Lipschitz bound on `ρ(·, z)` over compact `Icc 0 T ×ˢ closedBall 0 R₀`
  let fgrad_t : Z → ℝ := fun p => fderiv ℝ ρ p (1, (0, 0))
  obtain ⟨L_ρ0, hL_ρ0⟩ := hcomp_Z.bddAbove_image
    ((hρ_cd.continuous_fderiv (by simp)).clm_apply continuous_const).norm.continuousOn
  let L_ρ : ℝ := max L_ρ0 0
  have hLρ_nn : 0 ≤ L_ρ := le_max_right _ _
  have hρ_lip : ∀ (s t : Icc 0 T) (z : P), |ρ (s.1, z) - ρ (t.1, z)| ≤ L_ρ * |s.1 - t.1| := by
    intro s t z
    let γ : ℝ → ℝ := fun u => ρ (s.1 + u * (t.1 - s.1), z)
    have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ
        ((t.1 - s.1) * fderiv ℝ ρ (s.1 + u * (t.1 - s.1), z) (1, (0, 0))) (Icc 0 1) u := by
      intro u _
      have hline : HasDerivAt (fun r : ℝ => (s.1 + r * (t.1 - s.1), z))
          (t.1 - s.1, (0, 0)) u := by
        have h1 : HasDerivAt (fun r : ℝ => s.1 + r * (t.1 - s.1)) (t.1 - s.1) u := by
          have h0 := ((hasDerivAt_id u).mul_const (t.1 - s.1)).const_add s.1
          rw [one_mul] at h0
          exact h0
        exact h1.prodMk (hasDerivAt_const u z)
      have hcomp := (hρ_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u hline
      have hlin : (fderiv ℝ ρ (s.1 + u * (t.1 - s.1), z)) (t.1 - s.1, (0, 0)) =
          (t.1 - s.1) * fderiv ℝ ρ (s.1 + u * (t.1 - s.1), z) (1, (0, 0)) := by
        have hv : (t.1 - s.1, ((0 : V), (0 : V))) = (t.1 - s.1) • ((1 : ℝ), ((0 : V), (0 : V))) := by simp
        rw [hv, map_smul, smul_eq_mul]
      rw [hlin] at hcomp
      exact hcomp.hasDerivWithinAt
    by_cases hz : z ∈ closedBall (0 : P) R₀
    · have hbd : ∀ u ∈ Ico (0 : ℝ) 1,
          ‖(t.1 - s.1) * fderiv ℝ ρ (s.1 + u * (t.1 - s.1), z) (1, (0, 0))‖ ≤ L_ρ * |s.1 - t.1| := by
        intro u hu
        have hu_mem : s.1 + u * (t.1 - s.1) ∈ Icc 0 T := by
          have hs0 := s.2.1; have hs1 := s.2.2; have ht0 := t.2.1; have ht1 := t.2.2
          constructor <;> nlinarith [hu.1, hu.2.le]
        have hfd_bd : |fderiv ℝ ρ (s.1 + u * (t.1 - s.1), z) (1, (0, 0))| ≤ L_ρ :=
          (hL_ρ0 ⟨(s.1 + u * (t.1 - s.1), z), ⟨hu_mem, hz⟩, rfl⟩).trans (le_max_left _ _)
        rw [Real.norm_eq_abs, abs_mul, abs_sub_comm t.1 s.1]
        exact (mul_le_mul_of_nonneg_left hfd_bd (abs_nonneg _)).trans_eq (mul_comm _ _)
      have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv
        hbd 1 ⟨(zero_le_one : (0 : ℝ) ≤ 1), le_rfl⟩
      simpa [γ, Real.norm_eq_abs, norm_sub_rev] using hmv
    · have hz' : z ∉ closedBall (0 : P) R := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
      rw [hρ_supp (s.1, z) hz', hρ_supp (t.1, z) hz', sub_self, abs_zero]
      positivity
  have hw2_cont_of_lip : ∀ (η : Icc 0 T → ProbabilityMeasure P) (r : Icc 0 T → P → ℝ),
      (∀ t, Measurable (r t)) → (∀ t z, 0 ≤ r t z) →
      (∀ t, (η t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (r t z))) →
      (∀ s t z, |r s z - r t z| ≤ L_ρ * |s.1 - t.1|) →
      (∀ s t, ∀ z ∉ closedBall (0 : P) R₀, r s z - r t z = 0) →
      ∀ t : Icc 0 T, Tendsto (fun s => wasserstein 2 ((η s).map (WithLp.toLp 2)) ((η t).map (WithLp.toLp 2)))
        (𝓝 t) (𝓝 0) := by
    intro η r hr_m hr_nn hη_eq hr_lip hr_supp t
    let K_vol : ℝ := (volume (closedBall (0 : P) R₀)).toReal
    have hK_fin : volume (closedBall (0 : P) R₀) ≠ ⊤ :=
      (measure_closedBall_lt_top (x := (0 : P)) (r := R₀)).ne
    have hbd : ∀ s : Icc 0 T, wasserstein 2 ((η s).map (WithLp.toLp 2)) ((η t).map (WithLp.toLp 2)) ≤
        (ENNReal.ofReal (4 * R₀ ^ 2 * L_ρ * |s.1 - t.1|) * volume (closedBall (0 : P) R₀)) ^ (1 / 2 : ℝ) := by
      intro s
      have hofLp_m : Measurable (fun w : P2 => w.ofLp) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ V V).continuous.measurable
      have hsq := wasserstein_two_sq_le_two_lintegral_norm_sq_sub (volume : Measure P2)
        ((η s).map (WithLp.toLp 2)) ((η t).map (WithLp.toLp 2))
        ((hr_m s).comp hofLp_m)
        ((hr_m t).comp hofLp_m)
        (Eventually.of_forall fun w => hr_nn s w.ofLp)
        (Eventually.of_forall fun w => hr_nn t w.ofLp)
        (by rw [ProbabilityMeasure.toMeasure_map, hη_eq s]; exact map_toLp_withDensity_eq _ (hr_m s))
        (by rw [ProbabilityMeasure.toMeasure_map, hη_eq t]; exact map_toLp_withDensity_eq _ (hr_m t))
      have heLp : Measurable (WithLp.toLp 2 : P → P2) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous.measurable
      have hvol_map : (Measure.map (WithLp.toLp 2 : P → P2) volume : Measure P2) = volume :=
        (WithLp.volume_preserving_toLp V V).map_eq
      have hlint : (∫⁻ w : P2, ‖w‖ₑ ^ (2 : ℝ) * ENNReal.ofReal |r s w.ofLp - r t w.ofLp| ∂volume) ≤
          ENNReal.ofReal (2 * R₀ ^ 2 * L_ρ * |s.1 - t.1|) * volume (closedBall (0 : P) R₀) := by
        rw [← hvol_map, lintegral_map (by
          refine ((continuous_eNorm (E := P2)).measurable.pow_const 2).mul ?_
          exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
            (((hr_m s).comp hofLp_m).sub ((hr_m t).comp hofLp_m)))) heLp]
        calc ∫⁻ z : P, ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal |r s z - r t z|
            ≤ ∫⁻ z : P, (closedBall (0 : P) R₀).indicator
                (fun _ => ENNReal.ofReal (2 * R₀ ^ 2 * L_ρ * |s.1 - t.1|)) z := by
              refine lintegral_mono fun z => ?_
              by_cases hz : z ∈ closedBall (0 : P) R₀
              · rw [Set.indicator_of_mem hz, eNorm_two_withLp_prod (WithLp.toLp 2 z)]
                have hz1 : ‖z.1‖ ≤ R₀ := (norm_fst_le z).trans (mem_closedBall_zero_iff.mp hz)
                have hz2 : ‖z.2‖ ≤ R₀ := (norm_snd_le z).trans (mem_closedBall_zero_iff.mp hz)
                have hnorm_le : ‖z.1‖ₑ ^ (2 : ℝ) + ‖z.2‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (2 * R₀ ^ 2) := by
                  rw [ENNReal.rpow_two, ENNReal.rpow_two, ← ofReal_norm, ← ofReal_norm,
                    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
                    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
                  exact ENNReal.ofReal_le_ofReal (by
                    nlinarith [sq_le_sq' (by linarith [norm_nonneg z.1]) hz1,
                      sq_le_sq' (by linarith [norm_nonneg z.2]) hz2])
                have hdiff_le : ENNReal.ofReal |r s z - r t z| ≤ ENNReal.ofReal (L_ρ * |s.1 - t.1|) :=
                  ENNReal.ofReal_le_ofReal (hr_lip s t z)
                refine (mul_le_mul' hnorm_le hdiff_le).trans_eq ?_
                rw [← ENNReal.ofReal_mul (by positivity)]
                ring_nf
              · rw [hr_supp s t z hz, abs_zero, ENNReal.ofReal_zero, mul_zero]
                exact bot_le
          _ = ENNReal.ofReal (2 * R₀ ^ 2 * L_ρ * |s.1 - t.1|) * volume (closedBall (0 : P) R₀) := by
              rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const, mul_comm]
      have h2 := hsq.trans (mul_le_mul_of_nonneg_left hlint (by positivity))
      have hrhs : (2 : ℝ≥0∞) * (ENNReal.ofReal (2 * R₀ ^ 2 * L_ρ * |s.1 - t.1|) *
            volume (closedBall (0 : P) R₀)) =
          ENNReal.ofReal (4 * R₀ ^ 2 * L_ρ * |s.1 - t.1|) * volume (closedBall (0 : P) R₀) := by
        have h2e : (2 : ℝ≥0∞) * ENNReal.ofReal (2 * R₀ ^ 2 * L_ρ * |s.1 - t.1|) =
            ENNReal.ofReal (4 * R₀ ^ 2 * L_ρ * |s.1 - t.1|) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          ring_nf
        rw [← mul_assoc, h2e]
      rw [hrhs] at h2
      have hpow := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hpow
      exact hpow
    have hzero : Tendsto (fun s : Icc 0 T =>
        (ENNReal.ofReal (4 * R₀ ^ 2 * L_ρ * |s.1 - t.1|) * volume (closedBall (0 : P) R₀)) ^ (1 / 2 : ℝ))
        (𝓝 t) (𝓝 0) := by
      have htc : Tendsto (fun s : Icc 0 T => ENNReal.ofReal (4 * R₀ ^ 2 * L_ρ * |s.1 - t.1|)) (𝓝 t) (𝓝 0) := by
        have hc : Continuous (fun s : Icc 0 T => 4 * R₀ ^ 2 * L_ρ * |s.1 - t.1|) :=
          continuous_const.mul (continuous_subtype_val.sub continuous_const |>.abs)
        simpa [Function.comp_def, sub_self, abs_zero, mul_zero, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.comp hc).continuousAt (x := t) |>.tendsto
      have hmul := ENNReal.Tendsto.mul_const htc (Or.inr hK_fin)
      rw [zero_mul] at hmul
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2)] using
        (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp hmul
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero (fun _ => bot_le) hbd
  -- Uniform `W₂` convergence of `ν_n n t → ν t`
  have hw2_unif : Tendsto (fun n => ⨆ t : Icc 0 T,
      wasserstein 2 ((ν_n n t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2))) atTop (𝓝 0) := by
    have hsup_bd : ∀ n : ℕ, (⨆ t : Icc 0 T,
        wasserstein 2 ((ν_n n t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2))) ≤
        (2 * ENNReal.ofReal (δ_n n) * (ENNReal.ofReal M_2 + ENNReal.ofReal (2 * R₀ ^ 2))) ^ (1 / 2 : ℝ) := by
      intro n
      refine iSup_le fun t => ?_
      have hm_nt : Measurable (fun z : P => ρ_n n (t.1, z)) :=
        ((continuous_const.mul hw_cont).add
          (continuous_const.mul (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)))).measurable
      have hm_t : Measurable (fun z : P => ρ (t.1, z)) :=
        (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      have hofLp_m : Measurable (fun w : P2 => w.ofLp) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ V V).continuous.measurable
      have hsq := wasserstein_two_sq_le_two_lintegral_norm_sq_sub (volume : Measure P2)
        ((ν_n n t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2))
        (hm_nt.comp hofLp_m)
        (hm_t.comp hofLp_m)
        (Eventually.of_forall fun w => hρ_n_nn n _)
        (Eventually.of_forall fun w => hρ_nn _)
        (by rw [ProbabilityMeasure.toMeasure_map, hν_n_eq n t]; exact map_toLp_withDensity_eq _ hm_nt)
        (by rw [ProbabilityMeasure.toMeasure_map, hν t]; exact map_toLp_withDensity_eq _ hm_t)
      have heLp : Measurable (WithLp.toLp 2 : P → P2) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous.measurable
      have hvol_map : (Measure.map (WithLp.toLp 2 : P → P2) volume : Measure P2) = volume :=
        (WithLp.volume_preserving_toLp V V).map_eq
      have hlint : (∫⁻ w : P2, ‖w‖ₑ ^ (2 : ℝ) * ENNReal.ofReal |ρ_n n (t.1, w.ofLp) - ρ (t.1, w.ofLp)| ∂volume) ≤
          ENNReal.ofReal (δ_n n) * (ENNReal.ofReal M_w + ENNReal.ofReal (2 * R₀ ^ 2)) := by
        rw [← hvol_map, lintegral_map (by
          refine ((continuous_eNorm (E := P2)).measurable.pow_const 2).mul ?_
          exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
            ((hm_nt.comp hofLp_m).sub (hm_t.comp hofLp_m)))) heLp]
        have hdiff_le : ∀ z : P, ENNReal.ofReal |ρ_n n (t.1, z) - ρ (t.1, z)| ≤
            ENNReal.ofReal (δ_n n) * (ENNReal.ofReal (w_tilde z) + ENNReal.ofReal (ρ (t.1, z))) := by
          intro z
          rw [← ENNReal.ofReal_add (hw_nn z) (hρ_nn _), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsub : ρ_n n (t.1, z) - ρ (t.1, z) = δ_n n * (w_tilde z - ρ (t.1, z)) := by
            dsimp [ρ_n]; ring
          rw [hsub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ_n n)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hw_nn _), abs_of_nonneg (hρ_nn _)])
        have hpt1 : (∫⁻ z : P, ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal |ρ_n n (t.1, z) - ρ (t.1, z)|) ≤
            ENNReal.ofReal (δ_n n) *
              ((∫⁻ z : P, ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (w_tilde z)) +
               (∫⁻ z : P, ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (ρ (t.1, z)))) := by
          calc (∫⁻ z : P, ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal |ρ_n n (t.1, z) - ρ (t.1, z)|)
              ≤ ∫⁻ z : P, ENNReal.ofReal (δ_n n) *
                  (‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (w_tilde z) +
                   ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (ρ (t.1, z))) := by
                refine lintegral_mono fun z => ?_
                calc ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal |ρ_n n (t.1, z) - ρ (t.1, z)|
                    ≤ ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) *
                        (ENNReal.ofReal (δ_n n) * (ENNReal.ofReal (w_tilde z) + ENNReal.ofReal (ρ (t.1, z)))) :=
                      mul_le_mul_of_nonneg_left (hdiff_le z) bot_le
                  _ = _ := by ring
            _ = ENNReal.ofReal (δ_n n) *
                  ((∫⁻ z : P, ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (w_tilde z)) +
                   (∫⁻ z : P, ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (ρ (t.1, z)))) := by
                have heLp_norm : Measurable (fun z : P => ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ)) :=
                  ((continuous_eNorm (E := P2)).measurable.comp heLp).pow_const 2
                have hm_w : Measurable (fun z : P => ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (w_tilde z)) :=
                  heLp_norm.mul hw_cont.measurable.ennreal_ofReal
                have hm_r : Measurable (fun z : P => ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (ρ (t.1, z))) :=
                  heLp_norm.mul hm_t.ennreal_ofReal
                calc ∫⁻ z : P, ENNReal.ofReal (δ_n n) *
                      (‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (w_tilde z) +
                        ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (ρ (t.1, z)))
                    = ENNReal.ofReal (δ_n n) * ∫⁻ z : P,
                        ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (w_tilde z) +
                          ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (ρ (t.1, z)) :=
                      lintegral_const_mul _ (hm_w.add hm_r)
                  _ = _ := by rw [lintegral_add_left hm_w]
        refine hpt1.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) bot_le)
        · have hw_int_eq : (∫⁻ z : P, ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (w_tilde z)) =
              ENNReal.ofReal M_w := by
            have h1 : (∫⁻ z : P, ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (w_tilde z)) =
                ∫⁻ z : P, ENNReal.ofReal (w_tilde z * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := by
              refine lintegral_congr fun z => ?_
              rw [eNorm_two_withLp_prod (WithLp.toLp 2 z), ENNReal.rpow_two, ENNReal.rpow_two]
              simp only [WithLp.toLp_fst, WithLp.toLp_snd, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
                ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), mul_comm, ← ENNReal.ofReal_mul (hw_nn z)]
            have hw_sq_int : Integrable (fun z : P => w_tilde z * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) volume := by
              have h0 := integrable_norm_sq_phase_prod_stdGaussian (d := d)
              rw [← hw_eq_prod, integrable_withDensity_iff_integrable_smul₀'
                hw_cont.measurable.ennreal_ofReal.aemeasurable
                (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h0
              exact h0.congr (Eventually.of_forall fun z => by
                simp [ENNReal.toReal_ofReal (hw_nn z), smul_eq_mul])
            have hw_sq_eq : (∫ z : P, w_tilde z * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) = M_w := by
              dsimp [M_w]
              rw [← hw_eq_prod, integral_withDensity_eq_integral_toReal_smul₀
                hw_cont.measurable.ennreal_ofReal.aemeasurable
                (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
              refine integral_congr_ae (Eventually.of_forall fun z => ?_)
              simp [ENNReal.toReal_ofReal (hw_nn z), smul_eq_mul]
            rw [h1, ← ofReal_integral_eq_lintegral_ofReal hw_sq_int
              (Eventually.of_forall fun z => mul_nonneg (hw_nn z) (by positivity)), hw_sq_eq]
          rw [hw_int_eq]
        · have h1 : (∫⁻ z : P, ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (ρ (t.1, z))) ≤
              ENNReal.ofReal (2 * R₀ ^ 2) * ∫⁻ z : P, ENNReal.ofReal (ρ (t.1, z)) := by
            rw [← lintegral_const_mul _ hm_t.ennreal_ofReal]
            refine lintegral_mono fun z => ?_
            by_cases hz : z ∈ closedBall (0 : P) R₀
            · refine mul_le_mul_of_nonneg_right ?_ bot_le
              rw [eNorm_two_withLp_prod (WithLp.toLp 2 z), ENNReal.rpow_two, ENNReal.rpow_two,
                ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
                ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hz1 : ‖z.1‖ ≤ R₀ := (norm_fst_le z).trans (mem_closedBall_zero_iff.mp hz)
              have hz2 : ‖z.2‖ ≤ R₀ := (norm_snd_le z).trans (mem_closedBall_zero_iff.mp hz)
              simp only [WithLp.toLp_fst, WithLp.toLp_snd]
              nlinarith [sq_le_sq' (by linarith [norm_nonneg z.1, le_max_right R 0]) hz1,
                sq_le_sq' (by linarith [norm_nonneg z.2, le_max_right R 0]) hz2]
            · have hz' : z ∉ closedBall (0 : P) R := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
              rw [hρ_supp (t.1, z) hz', ENNReal.ofReal_zero, mul_zero, mul_zero]
          have hmass_t : (∫⁻ z : P, ENNReal.ofReal (ρ (t.1, z))) = 1 := by
            have h1' : (ν t : Measure P) univ = 1 := measure_univ
            rw [hν t, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1'
            exact h1'
          rw [hmass_t, mul_one] at h1
          exact h1
      have hMw_le : M_w ≤ M_2 := by dsimp [M_2]; linarith [sq_nonneg R₀]
      have hlint' := hlint.trans (mul_le_mul_of_nonneg_left
        (add_le_add_left (ENNReal.ofReal_le_ofReal hMw_le) _) bot_le)
      have h2 := hsq.trans (mul_le_mul_of_nonneg_left hlint' (by positivity))
      have hrpow := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hrpow
      refine hrpow.trans_eq ?_
      congr 1
      ring
    have hzero : Tendsto (fun n =>
        (2 * ENNReal.ofReal (δ_n n) * (ENNReal.ofReal M_2 + ENNReal.ofReal (2 * R₀ ^ 2))) ^ (1 / 2 : ℝ))
        atTop (𝓝 0) := by
      have hδ_tend : Tendsto (fun n : ℕ => ENNReal.ofReal (δ_n n)) atTop (𝓝 0) := by
        have ht : Tendsto δ_n atTop (𝓝 0) := by
          simpa [δ_n, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
        simpa [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp ht
      have h1 := ENNReal.Tendsto.const_mul hδ_tend (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
      rw [mul_zero] at h1
      have h2 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal M_2 + ENNReal.ofReal (2 * R₀ ^ 2)) h1
        (Or.inr (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩))
      rw [zero_mul] at h2
      have h3 : (fun n : ℕ => 2 * ENNReal.ofReal (δ_n n) * (ENNReal.ofReal M_2 + ENNReal.ofReal (2 * R₀ ^ 2))) =
          fun n => ((2 : ℝ≥0∞) * ENNReal.ofReal (δ_n n)) * (ENNReal.ofReal M_2 + ENNReal.ofReal (2 * R₀ ^ 2)) := rfl
      simpa only [h3, Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2)] using
        (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero (fun _ => bot_le) hsup_bd
  refine ⟨ν_n, hν_n_eq, ⟨M_2, hM_2_nn, ?_, hmom_bound_n⟩, ?_, ?_, ?_, ?_, hw2_unif⟩
  · intro t; exact (hmom_bound_ρ t).trans (by dsimp [M_2]; linarith)
  · intro n t
    have h0 : Integrable (fun z : P => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) (ν_n n t : Measure P) := by
      have hm_n : Measurable (fun z : P => ρ_n n (t.1, z)) :=
        ((continuous_const.mul hw_cont).add
          (continuous_const.mul (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)))).measurable
      rw [hν_n_eq n t, integrable_withDensity_iff_integrable_smul₀' hm_n.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hw_sq_int : Integrable (fun z : P => w_tilde z * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) volume := by
        have h1 := integrable_norm_sq_phase_prod_stdGaussian (d := d)
        rw [← hw_eq_prod, integrable_withDensity_iff_integrable_smul₀'
          hw_cont.measurable.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
        exact h1.congr (Eventually.of_forall fun z => by
          simp [ENNReal.toReal_ofReal (hw_nn z), smul_eq_mul])
      have hρt_int : Integrable (fun z : P => ρ (t.1, z)) volume := by
        have h1 : Integrable (fun _ : P => (1 : ℝ)) (ν t : Measure P) := integrable_const 1
        have hm_t : Measurable (fun z : P => ρ (t.1, z)) :=
          (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
        rw [hν t, integrable_withDensity_iff_integrable_smul₀'
          hm_t.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
        exact h1.congr (Eventually.of_forall fun z => by
          simp [ENNReal.toReal_ofReal (hρ_nn _), smul_eq_mul])
      have hdom : Integrable (fun z : P => δ_n n * (w_tilde z * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) +
          (1 - δ_n n) * (ρ (t.1, z) * (2 * R₀ ^ 2))) volume :=
        (hw_sq_int.const_mul _).add ((hρt_int.mul_const _).const_mul _)
      refine hdom.mono'
        ((hm_n.ennreal_ofReal.ennreal_toReal.aemeasurable.aestronglyMeasurable).smul
          ((continuous_norm.pow 2).comp continuous_fst |>.add
            ((continuous_norm.pow 2).comp continuous_snd)).aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_)
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hρ_n_nn n _),
        Real.norm_of_nonneg (mul_nonneg (hρ_n_nn n _) (by positivity))]
      dsimp [ρ_n]
      have hsub1 : (δ_n n * w_tilde z + (1 - δ_n n) * ρ (t.1, z)) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) =
          δ_n n * (w_tilde z * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) +
            (1 - δ_n n) * (ρ (t.1, z) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := by ring
      have hδ1 : 0 ≤ 1 - δ_n n := by
        have hle : δ_n n ≤ 1 := by
          dsimp [δ_n]
          rw [inv_le_one₀ (by positivity)]
          linarith
        exact sub_nonneg.mpr hle
      have hpt_bd : ρ (t.1, z) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≤ ρ (t.1, z) * (2 * R₀ ^ 2) := by
        by_cases hz : z ∈ closedBall (0 : P) R₀
        · refine mul_le_mul_of_nonneg_left ?_ (hρ_nn _)
          have hz1 : ‖z.1‖ ≤ R₀ := (norm_fst_le z).trans (mem_closedBall_zero_iff.mp hz)
          have hz2 : ‖z.2‖ ≤ R₀ := (norm_snd_le z).trans (mem_closedBall_zero_iff.mp hz)
          nlinarith [sq_le_sq' (by linarith [norm_nonneg z.1, le_max_right R 0]) hz1,
            sq_le_sq' (by linarith [norm_nonneg z.2, le_max_right R 0]) hz2]
        · have hz' : z ∉ closedBall (0 : P) R := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
          rw [hρ_supp (t.1, z) hz', zero_mul, zero_mul]
      rw [hsub1]
      gcongr
    exact hmom_fin_of_le (ν_n n t) (hmom_bound_n n t) ⟨h0, trivial⟩
  · intro t
    have h0 : Integrable (fun z : P => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) (ν t : Measure P) := by
      have hm_t : Measurable (fun z : P => ρ (t.1, z)) :=
        (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      rw [hν t, integrable_withDensity_iff_integrable_smul₀' hm_t.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hρt_int : Integrable (fun z : P => ρ (t.1, z)) volume := by
        have h1 : Integrable (fun _ : P => (1 : ℝ)) (ν t : Measure P) := integrable_const 1
        rw [hν t, integrable_withDensity_iff_integrable_smul₀' hm_t.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
        exact h1.congr (Eventually.of_forall fun z => by
          simp [ENNReal.toReal_ofReal (hρ_nn _), smul_eq_mul])
      refine (hρt_int.mul_const (2 * R₀ ^ 2)).mono'
        ((hm_t.ennreal_ofReal.ennreal_toReal.aemeasurable.aestronglyMeasurable).smul
          ((continuous_norm.pow 2).comp continuous_fst |>.add
            ((continuous_norm.pow 2).comp continuous_snd)).aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_)
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hρ_nn _),
        Real.norm_of_nonneg (mul_nonneg (hρ_nn _) (by positivity))]
      by_cases hz : z ∈ closedBall (0 : P) R₀
      · refine mul_le_mul_of_nonneg_left ?_ (hρ_nn _)
        have hz1 : ‖z.1‖ ≤ R₀ := (norm_fst_le z).trans (mem_closedBall_zero_iff.mp hz)
        have hz2 : ‖z.2‖ ≤ R₀ := (norm_snd_le z).trans (mem_closedBall_zero_iff.mp hz)
        nlinarith [sq_le_sq' (by linarith [norm_nonneg z.1]) hz1,
          sq_le_sq' (by linarith [norm_nonneg z.2]) hz2]
      · have hz' : z ∉ closedBall (0 : P) R := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
        rw [hρ_supp (t.1, z) hz', zero_mul, zero_mul]
    exact hmom_fin_of_le (ν t) ((hmom_bound_ρ t).trans (by dsimp [M_2]; linarith)) ⟨h0, trivial⟩
  · intro n t
    refine hw2_cont_of_lip (ν_n n) (fun s z => ρ_n n (s.1, z))
      (fun s => ((continuous_const.mul hw_cont).add
        (continuous_const.mul (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)))).measurable)
      (fun s z => hρ_n_nn n _) (fun s => hν_n_eq n s) ?_ ?_ t
    · intro s u z
      have hsub : ρ_n n (s.1, z) - ρ_n n (u.1, z) = (1 - δ_n n) * (ρ (s.1, z) - ρ (u.1, z)) := by
        dsimp [ρ_n]; ring
      have h1m : 0 ≤ 1 - δ_n n ∧ 1 - δ_n n ≤ 1 := by
        dsimp [δ_n]
        constructor
        · rw [sub_nonneg, inv_le_one₀ (by positivity)]; linarith
        · linarith [show 0 ≤ ((n : ℝ) + 2)⁻¹ by positivity]
      rw [hsub, abs_mul, abs_of_nonneg h1m.1]
      exact (mul_le_mul h1m.2 (hρ_lip s u z) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    · intro s u z hz
      have hz' : z ∉ closedBall (0 : P) R := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
      dsimp [ρ_n]
      rw [hρ_supp (s.1, z) hz', hρ_supp (u.1, z) hz']
      ring
  · intro t
    refine hw2_cont_of_lip ν (fun s z => ρ (s.1, z))
      (fun s => (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
      (fun s z => hρ_nn _) hν hρ_lip ?_ t
    intro s u z hz
    have hz' : z ∉ closedBall (0 : P) R := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
    rw [hρ_supp (s.1, z) hz', hρ_supp (u.1, z) hz', sub_self]

private lemma compact_comparison_rho_tp_integrable {T : ℝ}
    {ρ : Z → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ p : Z, 0 ≤ ρ p)
    {R : ℝ} (hρ_supp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → ρ p = 0) :
    Integrable ρ ((volume.restrict (Ioo 0 T)).prod volume) := by
  let ν_tp : Measure Z := (volume.restrict (Ioo 0 T)).prod volume
  let R₀ : ℝ := max R 0
  have hcomp_Z : IsCompact (Icc 0 T ×ˢ closedBall (0 : P) R₀) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R₀)
  obtain ⟨M_ρ, hM_ρ⟩ := hcomp_Z.bddAbove_image hρ_cd.continuous.continuousOn
  have hρ_bdd : ∀ (t : ℝ) (ht : t ∈ Ioo 0 T) (z : P), ‖ρ (t, z)‖ ≤ max M_ρ 0 := by
    intro t ht z
    rw [Real.norm_eq_abs, abs_of_nonneg (hρ_nn _)]
    by_cases hz : z ∈ closedBall (0 : P) R₀
    · exact (hM_ρ ⟨(t, z), ⟨Ioo_subset_Icc_self ht, hz⟩, rfl⟩).trans (le_max_left _ _)
    · have hz' : z ∉ closedBall (0 : P) R := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
      rw [hρ_supp (t, z) hz']
      exact le_max_right _ _
  let S : Set Z := Ioo 0 T ×ˢ closedBall (0 : P) R₀
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_closedBall
  have hS_fin : ν_tp S < ⊤ := by
    dsimp only [ν_tp, S]
    rw [Measure.prod_prod, Measure.restrict_apply_self]
    exact ENNReal.mul_lt_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      measure_closedBall_lt_top
  have hdom : Integrable (S.indicator fun _ : Z => max M_ρ 0) ν_tp :=
    (integrable_indicator_iff hS_meas).mpr (integrableOn_const hS_fin.ne)
  refine hdom.mono' hρ_cd.continuous.aestronglyMeasurable ?_
  have h_ae_t : ∀ᵐ p : Z ∂ν_tp, p.1 ∈ Ioo 0 T := by
    change ν_tp {p : Z | p.1 ∉ Ioo 0 T} = 0
    have hset : {p : Z | p.1 ∉ Ioo 0 T} = (Ioo 0 T)ᶜ ×ˢ (univ : Set P) := by ext p; simp
    rw [hset, Measure.prod_prod, Measure.restrict_apply' measurableSet_Ioo, compl_inter_self,
      measure_empty, zero_mul]
  filter_upwards [h_ae_t] with p hp_t
  by_cases hz : p.2 ∈ closedBall (0 : P) R₀
  · have hpS : p ∈ S := ⟨hp_t, hz⟩
    rw [Set.indicator_of_mem hpS]
    exact hρ_bdd p.1 hp_t p.2
  · have hz' : p.2 ∉ closedBall (0 : P) R := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
    rw [hρ_supp p hz', norm_zero]
    exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) p

private lemma compact_comparison_rho_integrable {T : ℝ}
    {ρ : Z → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ p : Z, 0 ≤ ρ p)
    {R : ℝ} (hρ_supp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → ρ p = 0) :
    Integrable (fun q : ℝ × P2 => ρ (q.1, q.2.ofLp)) ((volume.restrict (Ioo 0 T)).prod volume) := by
  have hmp : MeasurePreserving (fun q : ℝ × P2 => (q.1, q.2.ofLp))
      ((volume.restrict (Ioo 0 T)).prod volume) ((volume.restrict (Ioo 0 T)).prod volume) :=
    (MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod (WithLp.volume_preserving_ofLp V V)
  exact hmp.integrable_comp_of_integrable (compact_comparison_rho_tp_integrable hρ_cd hρ_nn hρ_supp)

private lemma compact_comparison_rho_n_integrable {T : ℝ}
    {ρ : Z → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ p : Z, 0 ≤ ρ p)
    {R : ℝ} (hρ_supp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → ρ p = 0) (n : ℕ) :
    Integrable (fun q : ℝ × P2 =>
      ((n : ℝ) + 2)⁻¹ * (stdGaussianPDFReal q.2.ofLp.1 * stdGaussianPDFReal q.2.ofLp.2) +
        (1 - ((n : ℝ) + 2)⁻¹) * ρ (q.1, q.2.ofLp))
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  let ν_tp : Measure Z := (volume.restrict (Ioo 0 T)).prod volume
  have hw_int : Integrable (fun z : P => stdGaussianPDFReal z.1 * stdGaussianPDFReal z.2) volume := by
    rw [Measure.volume_eq_prod]
    exact MetaMathlibExt.integrable_stdGaussianPDFReal.mul_prod MetaMathlibExt.integrable_stdGaussianPDFReal
  have hw_tp_int : Integrable (fun p : Z => stdGaussianPDFReal p.2.1 * stdGaussianPDFReal p.2.2) ν_tp := by
    have ht_fin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    exact hw_int.comp_snd (volume.restrict (Ioo 0 T))
  have hρ_tp_int : Integrable ρ ν_tp := compact_comparison_rho_tp_integrable hρ_cd hρ_nn hρ_supp
  have hmp : MeasurePreserving (fun q : ℝ × P2 => (q.1, q.2.ofLp))
      ((volume.restrict (Ioo 0 T)).prod volume) ν_tp :=
    (MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod (WithLp.volume_preserving_ofLp V V)
  exact hmp.integrable_comp_of_integrable
    ((hw_tp_int.const_mul (((n : ℝ) + 2)⁻¹)).add (hρ_tp_int.const_mul (1 - ((n : ℝ) + 2)⁻¹)))

private lemma compact_comparison_rho_toL1 {T : ℝ}
    {ρ : Z → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ p : Z, 0 ≤ ρ p)
    {R : ℝ} (hρ_supp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → ρ p = 0)
    (δ_n : ℕ → ℝ) (hδ_nn : ∀ n, 0 ≤ δ_n n) (hδ_tend : Tendsto δ_n atTop (𝓝 0))
    (w_tilde : P → ℝ) (hw_nn : ∀ z : P, 0 ≤ w_tilde z) (hw_int : Integrable w_tilde volume)
    (hρ_int : Integrable (fun q : ℝ × P2 => ρ (q.1, q.2.ofLp))
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hρ_n_int : ∀ n : ℕ, Integrable (fun q : ℝ × P2 =>
      δ_n n * w_tilde q.2.ofLp + (1 - δ_n n) * ρ (q.1, q.2.ofLp))
      ((volume.restrict (Ioo 0 T)).prod volume)) :
    Tendsto (fun n => (hρ_n_int n).toL1 (fun q : ℝ × P2 =>
      δ_n n * w_tilde q.2.ofLp + (1 - δ_n n) * ρ (q.1, q.2.ofLp))) atTop
      (𝓝 (hρ_int.toL1 (fun q => ρ (q.1, q.2.ofLp)))) := by
  let ν_tp : Measure Z := (volume.restrict (Ioo 0 T)).prod volume
  let ν_tp2 : Measure (ℝ × P2) := (volume.restrict (Ioo 0 T)).prod volume
  have hw_tp_int : Integrable (fun p : Z => w_tilde p.2) ν_tp := by
    have ht_fin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    exact hw_int.comp_snd (volume.restrict (Ioo 0 T))
  have hρ_tp_int : Integrable ρ ν_tp := compact_comparison_rho_tp_integrable hρ_cd hρ_nn hρ_supp
  have hρ_n_tp_int : ∀ n, Integrable (fun p : Z => δ_n n * w_tilde p.2 + (1 - δ_n n) * ρ p) ν_tp :=
    fun n => (hw_tp_int.const_mul (δ_n n)).add (hρ_tp_int.const_mul (1 - δ_n n))
  have hmp : MeasurePreserving (fun q : ℝ × P2 => (q.1, q.2.ofLp)) ν_tp2 ν_tp :=
    (MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod (WithLp.volume_preserving_ofLp V V)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_norm_le : ∀ n : ℕ,
      ‖(hρ_n_int n).toL1 (fun q : ℝ × P2 => δ_n n * w_tilde q.2.ofLp + (1 - δ_n n) * ρ (q.1, q.2.ofLp)) -
        hρ_int.toL1 (fun q => ρ (q.1, q.2.ofLp))‖ ≤
      δ_n n * ∫ p : Z, (w_tilde p.2 + ρ p) ∂ν_tp := by
    intro n
    rw [← Integrable.toL1_sub _ _ (hρ_n_int n) hρ_int, L1.norm_of_fun_eq_integral_norm]
    have heq_mp : (∫ q : ℝ × P2,
        ‖δ_n n * w_tilde q.2.ofLp + (1 - δ_n n) * ρ (q.1, q.2.ofLp) - ρ (q.1, q.2.ofLp)‖ ∂ν_tp2) =
        ∫ p : Z, ‖δ_n n * w_tilde p.2 + (1 - δ_n n) * ρ p - ρ p‖ ∂ν_tp := by
      have hm_g : AEStronglyMeasurable (fun p : Z =>
          ‖δ_n n * w_tilde p.2 + (1 - δ_n n) * ρ p - ρ p‖)
          (Measure.map (fun q : ℝ × P2 => (q.1, q.2.ofLp)) ν_tp2) := by
        rw [hmp.map_eq]
        exact ((hρ_n_tp_int n).sub hρ_tp_int).norm.aestronglyMeasurable
      rw [← hmp.map_eq, ← integral_map hmp.measurable.aemeasurable hm_g]
    change (∫ q : ℝ × P2,
        ‖δ_n n * w_tilde q.2.ofLp + (1 - δ_n n) * ρ (q.1, q.2.ofLp) - ρ (q.1, q.2.ofLp)‖ ∂ν_tp2) ≤ _
    rw [heq_mp, ← integral_const_mul]
    refine integral_mono ((hρ_n_tp_int n).sub hρ_tp_int).norm
      ((hw_tp_int.add hρ_tp_int).const_mul (δ_n n)) fun p => ?_
    have hsub : δ_n n * w_tilde p.2 + (1 - δ_n n) * ρ p - ρ p = δ_n n * (w_tilde p.2 - ρ p) := by ring
    rw [hsub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hδ_nn n)]
    refine mul_le_mul_of_nonneg_left ?_ (hδ_nn n)
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hw_nn p.2), abs_of_nonneg (hρ_nn p)])
  have hzero : Tendsto (fun n : ℕ => δ_n n * ∫ p : Z, (w_tilde p.2 + ρ p) ∂ν_tp) atTop (𝓝 0) := by
    simpa [zero_mul] using hδ_tend.mul_const _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun _ => norm_nonneg _) h_norm_le

private lemma compact_comparison_G_L2_convergence {T : ℝ} (hT : 0 < T) {U : V → ℝ}
    (hU : ContDiff ℝ ∞ U)
    {ρ : Z → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ p : Z, 0 ≤ ρ p)
    {F : Z → V} (hF_cd : ContDiff ℝ ∞ F) {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → ρ p = 0 ∧ F p = 0)
    (haction : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)) < ⊤) :
    MemLp (fun q : ℝ × P2 =>
        (Real.sqrt (ρ (q.1, q.2.ofLp)))⁻¹ •
          (F (q.1, q.2.ofLp) + ρ (q.1, q.2.ofLp) • (q.2.ofLp.1 - gradient U q.2.ofLp.1)))
      2 ((volume.restrict (Ioo 0 T)).prod volume) ∧
    (∀ n : ℕ, MemLp (fun q : ℝ × P2 =>
      (Real.sqrt (((n : ℝ) + 2)⁻¹ * (stdGaussianPDFReal q.2.ofLp.1 * stdGaussianPDFReal q.2.ofLp.2) +
        (1 - ((n : ℝ) + 2)⁻¹) * ρ (q.1, q.2.ofLp)))⁻¹ •
        ((1 - ((n : ℝ) + 2)⁻¹) •
          (F (q.1, q.2.ofLp) + ρ (q.1, q.2.ofLp) • (q.2.ofLp.1 - gradient U q.2.ofLp.1))))
      2 ((volume.restrict (Ioo 0 T)).prod volume)) ∧
    Tendsto (fun n : ℕ => eLpNorm (fun q : ℝ × P2 =>
      (Real.sqrt (((n : ℝ) + 2)⁻¹ * (stdGaussianPDFReal q.2.ofLp.1 * stdGaussianPDFReal q.2.ofLp.2) +
        (1 - ((n : ℝ) + 2)⁻¹) * ρ (q.1, q.2.ofLp)))⁻¹ •
        ((1 - ((n : ℝ) + 2)⁻¹) •
          (F (q.1, q.2.ofLp) + ρ (q.1, q.2.ofLp) • (q.2.ofLp.1 - gradient U q.2.ofLp.1))) -
      (Real.sqrt (ρ (q.1, q.2.ofLp)))⁻¹ •
        (F (q.1, q.2.ofLp) + ρ (q.1, q.2.ofLp) • (q.2.ofLp.1 - gradient U q.2.ofLp.1)))
      2 ((volume.restrict (Ioo 0 T)).prod volume)) atTop (𝓝 0) := by
  let δ_n : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
  let w_tilde : P → ℝ := fun z => stdGaussianPDFReal z.1 * stdGaussianPDFReal z.2
  let ρ_n : ℕ → Z → ℝ := fun n p => δ_n n * w_tilde p.2 + (1 - δ_n n) * ρ p
  let F_tilde : Z → V := fun p => F p + ρ p • (p.2.1 - gradient U p.2.1)
  let F_n : ℕ → Z → V := fun n p => (1 - δ_n n) • F_tilde p
  let ν_tp : Measure Z := (volume.restrict (Ioo 0 T)).prod volume
  let ν_tp2 : Measure (ℝ × P2) := (volume.restrict (Ioo 0 T)).prod volume
  let toOrig : ℝ × P2 → Z := fun q => (q.1, q.2.ofLp)
  have hmp : MeasurePreserving toOrig ν_tp2 ν_tp :=
    (MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod (WithLp.volume_preserving_ofLp V V)
  have hw_cont : Continuous w_tilde :=
    (contDiff_stdGaussianPDFReal.continuous.comp continuous_fst).mul
      (contDiff_stdGaussianPDFReal.continuous.comp continuous_snd)
  have hw_pos : ∀ z : P, 0 < w_tilde z := fun z => by dsimp [w_tilde, stdGaussianPDFReal]; positivity
  obtain ⟨hzero_ae, _, hG_mem_tp, _, hG_sq_tp⟩ :=
    compact_comparison_F_tilde_L2 hT hU hρ_cd hρ_nn hF_cd hsupp haction
  let G : Z → V := fun p => (Real.sqrt (ρ p))⁻¹ • F_tilde p
  let G_n : ℕ → Z → V := fun n p => (Real.sqrt (ρ_n n p))⁻¹ • F_n n p
  have hgrad_cont : Continuous (gradient U) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp ((contDiff_infty_iff_fderiv.mp hU).2.continuous)
  have hFt_cont : Continuous F_tilde :=
    hF_cd.continuous.add (hρ_cd.continuous.smul ((continuous_fst.comp continuous_snd).sub
      (hgrad_cont.comp (continuous_fst.comp continuous_snd))))
  have hG_n_meas : ∀ n, Measurable (G_n n) := fun n =>
    ((Real.continuous_sqrt.comp ((continuous_const.mul (hw_cont.comp continuous_snd)).add
      (continuous_const.mul hρ_cd.continuous))).measurable.inv).smul
        ((continuous_const (y := 1 - δ_n n)).smul hFt_cont).measurable
  have hG_meas : Measurable G :=
    (Real.continuous_sqrt.comp hρ_cd.continuous).measurable.inv.smul hFt_cont.measurable
  have hG_n_bd : ∀ n : ℕ, ∀ᵐ p : Z ∂ν_tp, ‖G_n n p‖ ≤ ‖G p‖ := by
    intro n
    filter_upwards [hzero_ae] with p hp0
    have hδ0 : 0 < δ_n n := by dsimp [δ_n]; positivity
    have hδ1 : δ_n n < 1 := by
      dsimp [δ_n]
      rw [inv_lt_one_iff₀]
      right; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1m : 0 < 1 - δ_n n := sub_pos.mpr hδ1
    by_cases hρp : ρ p = 0
    · have hFt0 : F_tilde p = 0 := by
        dsimp [F_tilde]; rw [hp0 hρp, hρp, zero_smul, add_zero]
      simp [G_n, G, F_n, hFt0]
    · have hρ_pos : 0 < ρ p := lt_of_le_of_ne (hρ_nn p) (Ne.symm hρp)
      have hρ_n_gt : (1 - δ_n n) * ρ p ≤ ρ_n n p := by
        dsimp [ρ_n]
        linarith [mul_pos hδ0 (hw_pos p.2)]
      have hρ_n_pos : 0 < ρ_n n p := lt_of_lt_of_le (mul_pos h1m hρ_pos) hρ_n_gt
      have hsqrt_ge : Real.sqrt (1 - δ_n n) * Real.sqrt (ρ p) ≤ Real.sqrt (ρ_n n p) := by
        rw [← Real.sqrt_mul h1m.le]
        exact Real.sqrt_le_sqrt hρ_n_gt
      have h1_eq : ‖G_n n p‖ = (1 - δ_n n) / Real.sqrt (ρ_n n p) * ‖F_tilde p‖ := by
        dsimp [G_n, F_n]
        rw [smul_comm, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1m.le,
          Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        ring
      have h2_eq : ‖G p‖ = (Real.sqrt (ρ p))⁻¹ * ‖F_tilde p‖ := by
        dsimp [G]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      rw [h1_eq, h2_eq]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hρ_n_pos)]
      calc 1 - δ_n n = Real.sqrt (1 - δ_n n) * Real.sqrt (1 - δ_n n) := (Real.mul_self_sqrt h1m.le).symm
        _ ≤ Real.sqrt (1 - δ_n n) * 1 := by
            gcongr
            exact Real.sqrt_le_one.mpr (by linarith)
        _ = 1 * Real.sqrt (1 - δ_n n) := mul_comm _ _
        _ = (Real.sqrt (ρ p))⁻¹ * (Real.sqrt (ρ p) * Real.sqrt (1 - δ_n n)) := by
            rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hρ_pos).ne', one_mul]
        _ ≤ (Real.sqrt (ρ p))⁻¹ * Real.sqrt (ρ_n n p) := by
            gcongr; linarith [hsqrt_ge]
  have hG_n_tend : ∀ᵐ p : Z ∂ν_tp, Tendsto (fun n => G_n n p) atTop (𝓝 (G p)) := by
    filter_upwards [hzero_ae] with p hp0
    have hδ_tend : Tendsto δ_n atTop (𝓝 0) := by
      simpa [δ_n, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    by_cases hρp : ρ p = 0
    · have hFt0 : F_tilde p = 0 := by
        dsimp [F_tilde]; rw [hp0 hρp, hρp, zero_smul, add_zero]
      have h0 : (fun n => G_n n p) = fun _ => (0 : V) := funext fun n => by
        simp [G_n, F_n, hFt0]
      have hg0 : G p = 0 := by simp [G, hFt0]
      rw [h0, hg0]
      exact tendsto_const_nhds
    · have hρ_pos : 0 < ρ p := lt_of_le_of_ne (hρ_nn p) (Ne.symm hρp)
      have h_coeff : Tendsto (fun n : ℕ => (Real.sqrt (ρ_n n p))⁻¹ * (1 - δ_n n))
          atTop (𝓝 ((Real.sqrt (ρ p))⁻¹)) := by
        have hρn_t : Tendsto (fun n => ρ_n n p) atTop (𝓝 (ρ p)) := by
          have h1 := (hδ_tend.mul_const (w_tilde p.2)).add
            (((tendsto_const_nhds (x := (1 : ℝ))).sub hδ_tend).mul_const (ρ p))
          simpa [ρ_n] using h1
        have hsq_t : Tendsto (fun n => Real.sqrt (ρ_n n p)) atTop (𝓝 (Real.sqrt (ρ p))) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp hρn_t
        have hinv_t : Tendsto (fun n => (Real.sqrt (ρ_n n p))⁻¹) atTop (𝓝 ((Real.sqrt (ρ p))⁻¹)) :=
          hsq_t.inv₀ (Real.sqrt_pos.mpr hρ_pos).ne'
        simpa [mul_one] using hinv_t.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ_tend)
      have hrew : (fun n => G_n n p) = fun n => ((Real.sqrt (ρ_n n p))⁻¹ * (1 - δ_n n)) • F_tilde p :=
        funext fun n => by dsimp [G_n, F_n]; rw [smul_smul]
      rw [hrew]
      exact h_coeff.smul_const (F_tilde p)
  have hG_n_mem_tp : ∀ n, MemLp (G_n n) 2 ν_tp := fun n => by
    refine (memLp_two_iff_integrable_sq_norm (hG_n_meas n).aestronglyMeasurable).mpr ?_
    refine hG_sq_tp.mono' ((hG_n_meas n).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hG_n_bd n] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hp 2
  have hsq_diff_tend : Tendsto (fun n => ∫ p : Z, ‖G_n n p - G p‖ ^ 2 ∂ν_tp) atTop (𝓝 0) := by
    have hdom_bd : ∀ n, ∀ᵐ p : Z ∂ν_tp, ‖‖G_n n p - G p‖ ^ 2‖ ≤ 4 * ‖G p‖ ^ 2 := by
      intro n
      filter_upwards [hG_n_bd n] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : ‖G_n n p - G p‖ ≤ 2 * ‖G p‖ :=
        (norm_sub_le _ _).trans (by linarith [hp])
      calc ‖G_n n p - G p‖ ^ 2 ≤ (2 * ‖G p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = 4 * ‖G p‖ ^ 2 := by ring
    have h_ae_zero : ∀ᵐ p : Z ∂ν_tp, Tendsto (fun n => ‖G_n n p - G p‖ ^ 2) atTop (𝓝 0) := by
      filter_upwards [hG_n_tend] with p hp
      have h1 : Tendsto (fun n => ‖G_n n p - G p‖ ^ 2) atTop (𝓝 (‖G p - G p‖ ^ 2)) :=
        ((hp.sub tendsto_const_nhds).norm).pow 2
      simpa using h1
    simpa using tendsto_integral_of_dominated_convergence (fun p : Z => 4 * ‖G p‖ ^ 2)
      (fun n => (((hG_n_meas n).sub hG_meas).norm.pow_const 2).aestronglyMeasurable)
      (hG_sq_tp.const_mul 4) hdom_bd h_ae_zero
  have hG_lp : MemLp (fun q : ℝ × P2 => (Real.sqrt (ρ (q.1, q.2.ofLp)))⁻¹ • F_tilde (q.1, q.2.ofLp))
      2 ν_tp2 := hG_mem_tp.comp_measurePreserving hmp
  have hG_n_lp : ∀ n, MemLp (fun q : ℝ × P2 =>
      (Real.sqrt (ρ_n n (q.1, q.2.ofLp)))⁻¹ • F_n n (q.1, q.2.ofLp)) 2 ν_tp2 := fun n =>
    (hG_n_mem_tp n).comp_measurePreserving hmp
  have hG_tendsto : Tendsto (fun n => eLpNorm (fun q : ℝ × P2 =>
      (Real.sqrt (ρ_n n (q.1, q.2.ofLp)))⁻¹ • F_n n (q.1, q.2.ofLp) -
      (Real.sqrt (ρ (q.1, q.2.ofLp)))⁻¹ • F_tilde (q.1, q.2.ofLp)) 2 ν_tp2) atTop (𝓝 0) := by
    have h_eq : ∀ n : ℕ, eLpNorm (fun q : ℝ × P2 =>
        (Real.sqrt (ρ_n n (q.1, q.2.ofLp)))⁻¹ • F_n n (q.1, q.2.ofLp) -
        (Real.sqrt (ρ (q.1, q.2.ofLp)))⁻¹ • F_tilde (q.1, q.2.ofLp)) 2 ν_tp2 =
        ENNReal.ofReal (∫ p : Z, ‖G_n n p - G p‖ ^ 2 ∂ν_tp) ^ (1 / 2 : ℝ) := by
      intro n
      have hcomp_eq : eLpNorm (fun q : ℝ × P2 => G_n n (toOrig q) - G (toOrig q)) 2 ν_tp2 =
          eLpNorm (fun p : Z => G_n n p - G p) 2 ν_tp :=
        eLpNorm_comp_measurePreserving ((hG_n_meas n).sub hG_meas).aestronglyMeasurable hmp
      change eLpNorm (fun q : ℝ × P2 => G_n n (toOrig q) - G (toOrig q)) 2 ν_tp2 = _
      rw [hcomp_eq]
      have hmem : MemLp (fun p : Z => G_n n p - G p) 2 ν_tp := (hG_n_mem_tp n).sub hG_mem_tp
      have hint_diff : Integrable (fun p : Z => ‖G_n n p - G p‖ ^ 2) ν_tp :=
        (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmem.aestronglyMeasurable,
        ENNReal.toReal_ofNat]
      have hlin : (∫⁻ p : Z, ‖G_n n p - G p‖ₑ ^ (2 : ℝ) ∂ν_tp) =
          ENNReal.ofReal (∫ p : Z, ‖G_n n p - G p‖ ^ 2 ∂ν_tp) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_diff (Eventually.of_forall fun _ => sq_nonneg _)]
        refine lintegral_congr fun p => ?_
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hlin, one_div]
    simp_rw [h_eq]
    have h1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsq_diff_tend
    rw [ENNReal.ofReal_zero] at h1
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2)] using
      (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp h1
  exact ⟨hG_lp, hG_n_lp, hG_tendsto⟩

private lemma norm_sub_sq_le {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  have h2 : ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x - y)]) h1
  nlinarith [h2, sq_nonneg (‖x‖ - ‖y‖)]

private lemma abs_real_inner_sub_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v x y : E) :
    |⟪v, x - y⟫| ≤ (‖x‖ ^ 2 + ‖v‖ ^ 2) + ‖y‖ ^ 2 := by
  have h1 := abs_real_inner_le_norm v (x - y)
  have h2 := norm_sub_sq_le x y
  nlinarith [sq_nonneg (‖v‖ - ‖x - y‖), sq_nonneg ‖v‖]

private lemma norm_le_one_add_norm_sq {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by
  nlinarith [sq_nonneg (‖x‖ - 1)]

private lemma abs_real_inner_le_two_mul_sum_sq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) :
    |⟪x, x - y⟫| ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  calc |⟪x, x - y⟫| ≤ ‖x‖ * ‖x - y‖ := abs_real_inner_le_norm x (x - y)
    _ ≤ ‖x‖ * (‖x‖ + ‖y‖) := mul_le_mul_of_nonneg_left (norm_sub_le x y) (norm_nonneg x)
    _ ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
        nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg ‖x‖, sq_nonneg ‖y‖]

private lemma integrable_sq_diff_of_transport {T : ℝ} {σ : ProbabilityMeasure V}
    (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    {R₀ : ℝ} {ρ : Z → ℝ} (hρ_supp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R₀ → ρ p = 0)
    (ν : C(Icc 0 T, ProbabilityMeasure P)) (t : Icc 0 T)
    (hν_null : (ν t : Measure P) (closedBall (0 : P) R₀)ᶜ = 0)
    (μ_spatial : C(Icc 0 T, ProbabilityMeasure V))
    (hsp_eq : (μ_spatial t : Measure V) = (ν t : Measure P).map Prod.fst)
    (T_t : V → V) (hT_meas : Measurable T_t)
    (hT_push : (μ_spatial t : Measure V).map T_t = (σ : Measure V)) :
    Integrable (fun x : V => ‖x - T_t x‖ ^ 2) (μ_spatial t : Measure V) ∧
    Integrable (fun z : P => ‖z.1 - T_t z.1‖ ^ 2) (ν t : Measure P) ∧
    Integrable (fun x : V => ‖x - T_t x‖) (μ_spatial t : Measure V) ∧
    Integrable (fun z : P => ‖z.1 - T_t z.1‖) (ν t : Measure P) := by
  have _ := hρ_supp
  have hcomp_P : IsCompact (closedBall (0 : P) R₀) := isCompact_closedBall 0 R₀
  have hν_int_cont : ∀ {ψ : P → ℝ}, Continuous ψ → Integrable ψ (ν t : Measure P) := by
    intro ψ hψ
    obtain ⟨M_ψ, hM_ψ⟩ := hcomp_P.bddAbove_image hψ.norm.continuousOn
    have h_ae : ∀ᵐ z ∂(ν t : Measure P), ‖ψ z‖ ≤ max M_ψ 0 := by
      have hm : ∀ᵐ z ∂(ν t : Measure P), z ∈ closedBall (0 : P) R₀ := by
        rw [← compl_compl (closedBall (0 : P) R₀)]; exact compl_mem_ae_iff.mpr hν_null
      filter_upwards [hm] with z hz
      exact (hM_ψ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    exact (integrable_const (max M_ψ 0)).mono' hψ.aestronglyMeasurable h_ae
  have hsp_int_cont : ∀ {ψ : V → ℝ}, Continuous ψ → Integrable ψ (μ_spatial t : Measure V) := by
    intro ψ hψ
    rw [hsp_eq, integrable_map_measure hψ.aestronglyMeasurable measurable_fst.aemeasurable]
    exact hν_int_cont (hψ.comp continuous_fst)
  have hσ_sq : Integrable (fun y : V => ‖y‖ ^ 2) (σ : Measure V) := by
    refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
    change (∫⁻ y : V, ‖‖y‖ ^ 2‖ₑ ∂(σ : Measure V)) < ⊤
    refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hσ2
    rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ← ENNReal.rpow_two]
  have hT2_sp : Integrable (fun x : V => ‖T_t x‖ ^ 2) (μ_spatial t : Measure V) :=
    (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
      hT_meas.aemeasurable).mp (by rwa [hT_push])
  have hT2_ν : Integrable (fun z : P => ‖T_t z.1‖ ^ 2) (ν t : Measure P) := by
    have hT2_am : AEStronglyMeasurable (fun x : V => ‖T_t x‖ ^ 2) ((ν t : Measure P).map Prod.fst) :=
      (hT_meas.norm.pow_const 2).aestronglyMeasurable
    rwa [hsp_eq, integrable_map_measure hT2_am measurable_fst.aemeasurable] at hT2_sp
  have hsq_sp : Integrable (fun x : V => ‖x - T_t x‖ ^ 2) (μ_spatial t : Measure V) := by
    have hx2 := hsp_int_cont (continuous_norm.pow 2)
    refine ((hx2.add hT2_sp).const_mul 2).mono'
      ((continuous_id.measurable.sub hT_meas).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact norm_sub_sq_le x (T_t x)
  have hsq_ν : Integrable (fun z : P => ‖z.1 - T_t z.1‖ ^ 2) (ν t : Measure P) := by
    have hx2 := hν_int_cont ((continuous_norm.pow 2).comp continuous_fst)
    refine ((hx2.add hT2_ν).const_mul 2).mono'
      ((continuous_fst.measurable.sub (hT_meas.comp measurable_fst)).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    dsimp only [Pi.add_apply, Pi.pow_apply, Function.comp_def]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact norm_sub_sq_le z.1 (T_t z.1)
  have h1_sp : Integrable (fun x : V => ‖x - T_t x‖) (μ_spatial t : Measure V) :=
    ((integrable_const (1 : ℝ)).add hsq_sp).mono'
      (continuous_id.measurable.sub hT_meas).norm.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact norm_le_one_add_norm_sq _)
  have h1_ν : Integrable (fun z : P => ‖z.1 - T_t z.1‖) (ν t : Measure P) :=
    ((integrable_const (1 : ℝ)).add hsq_ν).mono'
      (continuous_fst.measurable.sub (hT_meas.comp measurable_fst)).norm.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact norm_le_one_add_norm_sq _)
  exact ⟨hsq_sp, hsq_ν, h1_sp, h1_ν⟩

private lemma compact_comparison_static_shift {T : ℝ} {U : V → ℝ}
    (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v : V, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    {ρ : Z → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ p : Z, 0 ≤ ρ p)
    {R₀ : ℝ} (hρ_supp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R₀ → ρ p = 0)
    (ν : C(Icc 0 T, ProbabilityMeasure P)) (t : Icc 0 T)
    (hν_t : (ν t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ (t.1, z))))
    (hν_null : (ν t : Measure P) (closedBall (0 : P) R₀)ᶜ = 0)
    (μ_spatial : C(Icc 0 T, ProbabilityMeasure V))
    (hsp_eq : (μ_spatial t : Measure V) = (ν t : Measure P).map Prod.fst)
    {σ : ProbabilityMeasure V}
    (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    (T_t : V → V) (hT_meas : Measurable T_t)
    (hT_push : (μ_spatial t : Measure V).map T_t = (σ : Measure V))
    (hT_opt : (∫⁻ x : V, edist x (T_t x) ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) =
      transportCost 2 (μ_spatial t) σ)
    (hU_σ_int : Integrable U (σ : Measure V))
    (H_tot H_tot_tilde H_σ H_σ_tilde : ℝ)
    (hσ_diff_rew : H_σ - H_σ_tilde =
      (∫ y : V, (U y - stdGaussianPot y) ∂(σ : Measure V)) +
        Real.log (∫ x : V, Real.exp (-U x)) -
        Real.log (∫ x : V, Real.exp (-stdGaussianPot x)))
    (hint1 : Integrable (fun z : P => ρ (t.1, z) * Real.log (ρ (t.1, z) /
      ((Real.exp (-U z.1) / ∫ y : V, Real.exp (-U y)) * stdGaussianPDFReal z.2))) volume)
    (hint2 : Integrable (fun z : P => ρ (t.1, z) * Real.log (ρ (t.1, z) /
      (stdGaussianPDFReal z.1 * stdGaussianPDFReal z.2))) volume)
    (h1 : H_tot = ∫ z : P, ρ (t.1, z) * Real.log (ρ (t.1, z) /
      ((Real.exp (-U z.1) / ∫ y : V, Real.exp (-U y)) * stdGaussianPDFReal z.2)))
    (h2 : H_tot_tilde = ∫ z : P, ρ (t.1, z) * Real.log (ρ (t.1, z) /
      (stdGaussianPDFReal z.1 * stdGaussianPDFReal z.2))) :
    let D := (1 / 2 : ℝ) * (transportCost 2 (μ_spatial t) σ).toReal
    ∫ x : V, ⟪x - gradient U x, x - T_t x⟫ ∂(μ_spatial t : Measure V) ≤
      (H_tot_tilde - H_σ_tilde + D) - (H_tot - H_σ + K * D) := by
  intro D
  have hZ_tilde := integrable_exp_neg_stdGaussianPot (d := d)
  let w : P → ℝ := fun z =>
    (Real.exp (-U z.1) / ∫ y : V, Real.exp (-U y)) * stdGaussianPDFReal z.2
  let w_tilde : P → ℝ := fun z => stdGaussianPDFReal z.1 * stdGaussianPDFReal z.2
  have hw_pos : ∀ z : P, 0 < w z := gibbs_phase_density_pos U hZ
  have hwt_pos : ∀ z : P, 0 < w_tilde z := fun z => by dsimp [w_tilde, stdGaussianPDFReal]; positivity
  have hcomp_P : IsCompact (closedBall (0 : P) R₀) := isCompact_closedBall 0 R₀
  have hν_int_cont : ∀ {ψ : P → ℝ}, Continuous ψ → Integrable ψ (ν t : Measure P) := by
    intro ψ hψ
    obtain ⟨M_ψ, hM_ψ⟩ := hcomp_P.bddAbove_image hψ.norm.continuousOn
    have h_ae : ∀ᵐ z ∂(ν t : Measure P), ‖ψ z‖ ≤ max M_ψ 0 := by
      have hm : ∀ᵐ z ∂(ν t : Measure P), z ∈ closedBall (0 : P) R₀ := by
        rw [← compl_compl (closedBall (0 : P) R₀)]; exact compl_mem_ae_iff.mpr hν_null
      filter_upwards [hm] with z hz
      exact (hM_ψ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    exact (integrable_const (max M_ψ 0)).mono' hψ.aestronglyMeasurable h_ae
  have hsp_int_cont : ∀ {ψ : V → ℝ}, Continuous ψ → Integrable ψ (μ_spatial t : Measure V) := by
    intro ψ hψ
    rw [hsp_eq, integrable_map_measure hψ.aestronglyMeasurable measurable_fst.aemeasurable]
    exact hν_int_cont (hψ.comp continuous_fst)
  obtain ⟨hsq_diff_int, _, hdiff_int, _⟩ :=
    integrable_sq_diff_of_transport hσ2 hρ_supp ν t hν_null μ_spatial hsp_eq T_t hT_meas hT_push
  have hD_eq_int : D = (1 / 2 : ℝ) * ∫ x : V, ‖x - T_t x‖ ^ 2 ∂(μ_spatial t : Measure V) := by
    dsimp [D]
    rw [← hT_opt]
    have hlin_eq : (∫⁻ x : V, edist x (T_t x) ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) =
        ENNReal.ofReal (∫ x : V, ‖x - T_t x‖ ^ 2 ∂(μ_spatial t : Measure V)) := by
      calc (∫⁻ x : V, edist x (T_t x) ^ (2 : ℝ) ∂(μ_spatial t : Measure V))
          = ∫⁻ x : V, ENNReal.ofReal (‖x - T_t x‖ ^ 2) ∂(μ_spatial t : Measure V) := by
            refine lintegral_congr fun x => ?_
            rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
        _ = ENNReal.ofReal (∫ x : V, ‖x - T_t x‖ ^ 2 ∂(μ_spatial t : Measure V)) :=
            (ofReal_integral_eq_lintegral_ofReal hsq_diff_int
              (Eventually.of_forall fun _ => sq_nonneg _)).symm
    rw [hlin_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hH_t_eq : H_tot_tilde - H_tot =
      (∫ x : V, (stdGaussianPot x - U x) ∂(μ_spatial t : Measure V)) +
        Real.log (∫ x : V, Real.exp (-stdGaussianPot x)) -
        Real.log (∫ x : V, Real.exp (-U x)) := by
    rw [h2, h1, ← integral_sub hint2 hint1]
    have hsub_eq : (fun z : P =>
        ρ (t.1, z) * Real.log (ρ (t.1, z) / w_tilde z) -
        ρ (t.1, z) * Real.log (ρ (t.1, z) / w z)) =
        fun z => ρ (t.1, z) * (stdGaussianPot z.1 - U z.1 +
          (Real.log (∫ x : V, Real.exp (-stdGaussianPot x)) - Real.log (∫ x : V, Real.exp (-U x)))) := by
      funext z
      by_cases hρ0 : ρ (t.1, z) = 0
      · simp [hρ0]
      · have hρpos : 0 < ρ (t.1, z) := lt_of_le_of_ne (hρ_nn _) (Ne.symm hρ0)
        have hZU_pos : 0 < ∫ x : V, Real.exp (-U x) := gibbs_partition_pos hZ
        have hZt_pos : 0 < ∫ x : V, Real.exp (-stdGaussianPot x) := gibbs_partition_pos hZ_tilde
        have hstd_eq : stdGaussianPDFReal z.1 =
            Real.exp (-stdGaussianPot z.1) / ∫ y : V, Real.exp (-stdGaussianPot y) :=
          (div_integral_stdGaussianPot_eq (d := d) z.1).symm
        rw [Real.log_div hρpos.ne' (hwt_pos z).ne', Real.log_div hρpos.ne' (hw_pos z).ne']
        dsimp only [w_tilde, w]
        rw [hstd_eq,
          Real.log_mul (div_pos (Real.exp_pos _) hZt_pos).ne' (stdGaussianPDFReal_nonneg z.2 |>.lt_of_ne'
            (by unfold stdGaussianPDFReal; positivity)).ne',
          Real.log_mul (div_pos (Real.exp_pos _) hZU_pos).ne' (stdGaussianPDFReal_nonneg z.2 |>.lt_of_ne'
            (by unfold stdGaussianPDFReal; positivity)).ne',
          Real.log_div (Real.exp_pos _).ne' hZt_pos.ne', Real.log_div (Real.exp_pos _).ne' hZU_pos.ne',
          Real.log_exp, Real.log_exp]
        ring
    rw [hsub_eq]
    have hrew_ν : (∫ z : P, ρ (t.1, z) * (stdGaussianPot z.1 - U z.1 +
          (Real.log (∫ x : V, Real.exp (-stdGaussianPot x)) - Real.log (∫ x : V, Real.exp (-U x))))) =
        ∫ z : P, (stdGaussianPot z.1 - U z.1 +
          (Real.log (∫ x : V, Real.exp (-stdGaussianPot x)) - Real.log (∫ x : V, Real.exp (-U x))))
          ∂(ν t : Measure P) := by
      have hρ_m : Measurable (fun z : P => ρ (t.1, z)) :=
        (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      rw [hν_t, integral_withDensity_eq_integral_toReal_smul₀ hρ_m.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hρ_nn _), smul_eq_mul]
    have hdiff_ν_int : Integrable (fun z : P => stdGaussianPot z.1 - U z.1) (ν t : Measure P) :=
      hν_int_cont ((contDiff_stdGaussianPot.continuous.comp continuous_fst).sub
        (hU.continuous.comp continuous_fst))
    have hdiff_x_am : AEStronglyMeasurable (fun x : V => stdGaussianPot x - U x)
        ((ν t : Measure P).map Prod.fst) :=
      (contDiff_stdGaussianPot.continuous.sub hU.continuous).aestronglyMeasurable
    rw [hrew_ν, integral_add hdiff_ν_int (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, hsp_eq,
      integral_map measurable_fst.aemeasurable hdiff_x_am]
    ring
  have hgrad_cd : ContDiff ℝ ∞ (gradient U) :=
    (InnerProductSpace.toDual ℝ V).symm.contDiff.comp ((contDiff_infty_iff_fderiv.mp hU).2)
  have hgrad_x_int : Integrable (fun x : V => ⟪x - gradient U x, x - T_t x⟫)
      (μ_spatial t : Measure V) := by
    have hcomp_V : IsCompact (closedBall (0 : V) R₀) := isCompact_closedBall 0 R₀
    obtain ⟨M_dg, hM_dg⟩ := hcomp_V.bddAbove_image
      ((continuous_id.sub hgrad_cd.continuous).norm.continuousOn)
    have h_ae_V : ∀ᵐ x ∂(μ_spatial t : Measure V), x ∈ closedBall (0 : V) R₀ := by
      have h1' : (μ_spatial t : Measure V) (closedBall (0 : V) R₀)ᶜ = 0 := by
        rw [hsp_eq, Measure.map_apply measurable_fst measurableSet_closedBall.compl]
        refine measure_mono_null (fun z hz => ?_) hν_null
        intro hz_in
        exact hz (mem_closedBall_zero_iff.mpr ((norm_fst_le z).trans (mem_closedBall_zero_iff.mp hz_in)))
      rw [← compl_compl (closedBall (0 : V) R₀)]
      exact compl_mem_ae_iff.mpr h1'
    refine (hdiff_int.const_mul (max M_dg 0)).mono'
      ((continuous_inner.measurable.comp
        (((continuous_id.sub hgrad_cd.continuous).measurable).prodMk
          (measurable_id.sub hT_meas))).aestronglyMeasurable) ?_
    filter_upwards [h_ae_V] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((hM_dg ⟨x, hx, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))
  have hx_inner : Integrable (fun x : V => ⟪x, x - T_t x⟫) (μ_spatial t : Measure V) := by
    have hx2 := hsp_int_cont (continuous_norm.pow 2)
    have hσ_sq : Integrable (fun y : V => ‖y‖ ^ 2) (σ : Measure V) := by
      refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
      change (∫⁻ y : V, ‖‖y‖ ^ 2‖ₑ ∂(σ : Measure V)) < ⊤
      refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hσ2
      rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm, ← ENNReal.rpow_two]
    have hT2 : Integrable (fun x : V => ‖T_t x‖ ^ 2) (μ_spatial t : Measure V) :=
      (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
        hT_meas.aemeasurable).mp (by rwa [hT_push])
    refine ((hx2.add hT2).const_mul 2).mono'
      ((continuous_inner.measurable.comp (measurable_id.prodMk (measurable_id.sub hT_meas))).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.add_apply, Pi.pow_apply]
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_two_mul_sum_sq x (T_t x)
  have hg_inner : Integrable (fun x : V => ⟪gradient U x, x - T_t x⟫) (μ_spatial t : Measure V) :=
    (hx_inner.sub hgrad_x_int).congr (Eventually.of_forall fun x => by
      dsimp only [Pi.sub_apply]; rw [inner_sub_left]; ring)
  have hUT_int : Integrable (fun x : V => U (T_t x)) (μ_spatial t : Measure V) :=
    (integrable_map_measure hU.continuous.aestronglyMeasurable hT_meas.aemeasurable).mp
      (by rwa [hT_push])
  have hUtT_int : Integrable (fun x : V => stdGaussianPot (T_t x)) (μ_spatial t : Measure V) := by
    have hσ_sq : Integrable (fun y : V => ‖y‖ ^ 2) (σ : Measure V) := by
      refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
      change (∫⁻ y : V, ‖‖y‖ ^ 2‖ₑ ∂(σ : Measure V)) < ⊤
      refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hσ2
      rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm, ← ENNReal.rpow_two]
    exact (integrable_map_measure contDiff_stdGaussianPot.continuous.aestronglyMeasurable
      hT_meas.aemeasurable).mp (by rw [hT_push]; exact hσ_sq.div_const 2)
  have hU_x_int : Integrable U (μ_spatial t : Measure V) := hsp_int_cont hU.continuous
  have hUt_x_int : Integrable stdGaussianPot (μ_spatial t : Measure V) :=
    hsp_int_cont contDiff_stdGaussianPot.continuous
  have hσ_rew_U : (∫ y : V, U y ∂(σ : Measure V)) =
      ∫ x : V, U (T_t x) ∂(μ_spatial t : Measure V) := by
    rw [← hT_push, integral_map hT_meas.aemeasurable hU.continuous.aestronglyMeasurable]
  have hσ_rew_Ut : (∫ y : V, stdGaussianPot y ∂(σ : Measure V)) =
      ∫ x : V, stdGaussianPot (T_t x) ∂(μ_spatial t : Measure V) := by
    rw [← hT_push,
      integral_map hT_meas.aemeasurable contDiff_stdGaussianPot.continuous.aestronglyMeasurable]
  have hσ_diff_int : (∫ y : V, (U y - stdGaussianPot y) ∂(σ : Measure V)) =
      ∫ x : V, (U (T_t x) - stdGaussianPot (T_t x)) ∂(μ_spatial t : Measure V) := by
    have hUt_σ_int : Integrable stdGaussianPot (σ : Measure V) := by
      have hσ_sq : Integrable (fun y : V => ‖y‖ ^ 2) (σ : Measure V) := by
        refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
        change (∫⁻ y : V, ‖‖y‖ ^ 2‖ₑ ∂(σ : Measure V)) < ⊤
        refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hσ2
        rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm, ← ENNReal.rpow_two]
      exact hσ_sq.div_const 2
    rw [integral_sub hU_σ_int hUt_σ_int, hσ_rew_U, hσ_rew_Ut, ← integral_sub hUT_int hUtT_int]
  have h_quad_ineq :
      ∫ x : V, ((K / 2) * ‖x - T_t x‖ ^ 2 - ⟪gradient U x, x - T_t x⟫) ∂(μ_spatial t : Measure V) ≤
        ∫ x : V, (U (T_t x) - U x) ∂(μ_spatial t : Measure V) := by
    refine integral_mono ((hsq_diff_int.const_mul (K / 2)).sub hg_inner) (hUT_int.sub hU_x_int) fun x => ?_
    have hq := quadratic_lower_bound_of_hessian_lower_bound (hU.of_le (by simp)) hK x (T_t x)
    rw [← inner_gradient_left] at hq
    have hsym : ‖T_t x - x‖ ^ 2 = ‖x - T_t x‖ ^ 2 := by rw [norm_sub_rev]
    have hsym_in : ⟪gradient U x, T_t x - x⟫ = -⟪gradient U x, x - T_t x⟫ := by
      rw [← inner_neg_right, neg_sub]
    rw [hsym, hsym_in] at hq
    linarith
  have h_ut_id : ∫ x : V, (stdGaussianPot (T_t x) - stdGaussianPot x) ∂(μ_spatial t : Measure V) =
      D - ∫ x : V, ⟪x, x - T_t x⟫ ∂(μ_spatial t : Measure V) := by
    rw [hD_eq_int, ← integral_const_mul, ← integral_sub (hsq_diff_int.const_mul (1 / 2)) hx_inner]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [stdGaussianPot, Pi.sub_apply]
    have hnorm : ‖x - T_t x‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, T_t x⟫ + ‖T_t x‖ ^ 2 := norm_sub_sq_real x (T_t x)
    have hin : ⟪x, x - T_t x⟫ = ‖x‖ ^ 2 - ⟪x, T_t x⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  have h_lhs : (∫ x : V, ⟪x - gradient U x, x - T_t x⟫ ∂(μ_spatial t : Measure V)) =
      (∫ x : V, ⟪x, x - T_t x⟫ ∂(μ_spatial t : Measure V)) -
        ∫ x : V, ⟪gradient U x, x - T_t x⟫ ∂(μ_spatial t : Measure V) := by
    rw [← integral_sub hx_inner hg_inner]
    refine integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only [Pi.sub_apply]; rw [inner_sub_left])
  have h_rhs1 : H_tot_tilde - H_tot =
      (∫ x : V, stdGaussianPot x ∂(μ_spatial t : Measure V)) -
        (∫ x : V, U x ∂(μ_spatial t : Measure V)) +
        Real.log (∫ x : V, Real.exp (-stdGaussianPot x)) -
        Real.log (∫ x : V, Real.exp (-U x)) := by
    rw [hH_t_eq, integral_sub hUt_x_int hU_x_int]
  have h_rhs2 : H_σ - H_σ_tilde =
      (∫ x : V, U (T_t x) ∂(μ_spatial t : Measure V)) -
        (∫ x : V, stdGaussianPot (T_t x) ∂(μ_spatial t : Measure V)) +
        Real.log (∫ x : V, Real.exp (-U x)) -
        Real.log (∫ x : V, Real.exp (-stdGaussianPot x)) := by
    rw [hσ_diff_rew, hσ_diff_int, integral_sub hUT_int hUtT_int]
  have h_quad_split : (K * D) - ∫ x : V, ⟪gradient U x, x - T_t x⟫ ∂(μ_spatial t : Measure V) ≤
      (∫ x : V, U (T_t x) ∂(μ_spatial t : Measure V)) - ∫ x : V, U x ∂(μ_spatial t : Measure V) := by
    have hK_eq : K * D = ∫ x : V, (K / 2) * ‖x - T_t x‖ ^ 2 ∂(μ_spatial t : Measure V) := by
      rw [hD_eq_int, ← mul_assoc, mul_one_div, ← integral_const_mul]
    rw [hK_eq, ← integral_sub (hsq_diff_int.const_mul (K / 2)) hg_inner]
    exact h_quad_ineq.trans_eq (integral_sub hUT_int hU_x_int)
  have h_ut_split : (∫ x : V, stdGaussianPot (T_t x) ∂(μ_spatial t : Measure V)) -
      ∫ x : V, stdGaussianPot x ∂(μ_spatial t : Measure V) =
      D - ∫ x : V, ⟪x, x - T_t x⟫ ∂(μ_spatial t : Measure V) := by
    rw [← integral_sub hUtT_int hUt_x_int]
    exact h_ut_id
  linarith [h_lhs, h_rhs1, h_rhs2, h_quad_split, h_ut_split]

/-- Continuity, `L¹(0, T)` mixture-entropy convergence wrt `μ̃`, and exact reference-shift
comparison between `μ̃` and `μ` for compactly supported paths. -/
private lemma compact_comparison_entropies_and_shift {T : ℝ} (hT : 0 < T) {U : V → ℝ}
    (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (hμX2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(gibbsMeasure volume U hZ)) < ⊤)
    {K : ℝ} (hK : ∀ x v : V, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    {ρ : Z → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ p : Z, 0 ≤ ρ p)
    {F : Z → V} (hF_cd : ContDiff ℝ ∞ F) {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → ρ p = 0 ∧ F p = 0)
    (_hmass : ∀ t ∈ Icc 0 T, (∫ z : P, ρ (t, z)) = 1)
    (haction : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)) < ⊤)
    (ν : C(Icc 0 T, ProbabilityMeasure P))
    (hν : ∀ t : Icc 0 T, (ν t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ (t.1, z))))
    (μ_spatial : C(Icc 0 T, ProbabilityMeasure V))
    (hμ_sp : ∀ t : Icc 0 T, μ_spatial t = (ν t).map Prod.fst)
    {σ : ProbabilityMeasure V}
    (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    (hσ_ent : klDiv (σ : Measure V) (gibbsMeasure volume U hZ) ≠ ⊤)
    (T_opt : Icc 0 T → V → V)
    (hT_meas : ∀ t : Icc 0 T, Measurable (T_opt t))
    (hT_push : ∀ t : Icc 0 T, (μ_spatial t : Measure V).map (T_opt t) = (σ : Measure V))
    (hT_opt : ∀ t : Icc 0 T,
      (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) =
        transportCost 2 (μ_spatial t) σ) :
    let δ_n : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
    let w_tilde : P → ℝ := fun z => stdGaussianPDFReal z.1 * stdGaussianPDFReal z.2
    let f_n : ℕ → Z → ℝ := fun n p => (1 - δ_n n) * (ρ p / w_tilde p.2)
    let μX : Measure V := gibbsMeasure volume U hZ
    let μ : Measure P := μX.prod (stdGaussian V)
    let μ_tilde_X : Measure V := gibbsMeasure volume stdGaussianPot integrable_exp_neg_stdGaussianPot
    let μ_tilde : Measure P := μ_tilde_X.prod (stdGaussian V)
    let D : Icc 0 T → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 (μ_spatial t) σ).toReal
    let H_tot : Icc 0 T → ℝ := fun t => (klDiv (ν t : Measure P) μ).toReal
    let H_x : Icc 0 T → ℝ := fun t => (klDiv (μ_spatial t : Measure V) μX).toReal
    let H_v : Icc 0 T → ℝ := fun t => H_tot t - H_x t
    let H_σ : ℝ := (klDiv (σ : Measure V) μX).toReal
    let H_tot_tilde : Icc 0 T → ℝ := fun t => (klDiv (ν t : Measure P) μ_tilde).toReal
    let H_x_tilde : Icc 0 T → ℝ := fun t => (klDiv (μ_spatial t : Measure V) μ_tilde_X).toReal
    let H_v_tilde : Icc 0 T → ℝ := fun t => H_tot_tilde t - H_x_tilde t
    let H_σ_tilde : ℝ := (klDiv (σ : Measure V) μ_tilde_X).toReal
    let F_tilde : Z → V := fun p => F p + ρ p • (p.2.1 - gradient U p.2.1)
    let Ctrl : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪F (t.1, z), z.1 - T_opt t z.1⟫
    let Ctrl_tilde : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪F_tilde (t.1, z), z.1 - T_opt t z.1⟫
    (∀ t : Icc 0 T,
      klDiv (ν t : Measure P) μ ≠ ⊤ ∧ klDiv (μ_spatial t : Measure V) μX ≠ ⊤ ∧
      klDiv (ν t : Measure P) μ_tilde ≠ ⊤ ∧ klDiv (μ_spatial t : Measure V) μ_tilde_X ≠ ⊤) ∧
    Continuous H_tot ∧ Continuous H_x ∧ Continuous H_v ∧
    Continuous H_tot_tilde ∧ Continuous H_x_tilde ∧ Continuous H_v_tilde ∧
    (∀ t : Icc 0 T, H_v t = H_v_tilde t) ∧
    (∀ (n : ℕ) (t : Icc 0 T),
      let ν_nt : Measure P := μ_tilde.withDensity (fun z => ENNReal.ofReal (δ_n n + f_n n (t.1, z)))
      let q_nt : V → ℝ := smoothPerturbMarginal (δ_n n) (f_n n) t.1
      let μ_sp_nt : Measure V := μ_tilde_X.withDensity (fun x => ENNReal.ofReal (q_nt x))
      |(klDiv ν_nt μ_tilde).toReal - H_tot_tilde t| ≤
        δ_n n * H_tot_tilde t + |δ_n n * Real.log (δ_n n) + (1 - δ_n n) * Real.log (1 - δ_n n)| ∧
      |(klDiv μ_sp_nt μ_tilde_X).toReal - H_x_tilde t| ≤
        δ_n n * H_x_tilde t + |δ_n n * Real.log (δ_n n) + (1 - δ_n n) * Real.log (1 - δ_n n)|) ∧
    (∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 T),
      let ts : Icc 0 T := projIcc 0 T hT.le t
      (H_tot ts - H_σ + K * D ts) - Ctrl ts ≤
        (H_tot_tilde ts - H_σ_tilde + D ts) - Ctrl_tilde ts) := by
  intro δ_n w_tilde f_n μX μ μ_tilde_X μ_tilde D H_tot H_x H_v H_σ
    H_tot_tilde H_x_tilde H_v_tilde H_σ_tilde F_tilde Ctrl Ctrl_tilde
  have hZ_tilde := integrable_exp_neg_stdGaussianPot (d := d)
  have hμX_prob : IsProbabilityMeasure μX := isProbabilityMeasure_gibbsMeasure hZ
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hμtX_prob : IsProbabilityMeasure μ_tilde_X := isProbabilityMeasure_gibbsMeasure hZ_tilde
  have hμt_prob : IsProbabilityMeasure μ_tilde := inferInstance
  have hμtX_eq : μ_tilde_X = stdGaussian V := gibbsMeasure_stdGaussianPot_eq hZ_tilde
  let w : P → ℝ := fun z =>
    (Real.exp (-U z.1) / ∫ y : V, Real.exp (-U y)) * stdGaussianPDFReal z.2
  have hw_cont : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hw_pos : ∀ z : P, 0 < w z := gibbs_phase_density_pos U hZ
  have hwt_cont : Continuous w_tilde :=
    (contDiff_stdGaussianPDFReal.continuous.comp continuous_fst).mul
      (contDiff_stdGaussianPDFReal.continuous.comp continuous_snd)
  have hwt_pos : ∀ z : P, 0 < w_tilde z := fun z => by dsimp [w_tilde, stdGaussianPDFReal]; positivity
  let R₀ : ℝ := max R 0
  have hcomp_P : IsCompact (closedBall (0 : P) R₀) := isCompact_closedBall 0 R₀
  have hcomp_Z : IsCompact (Icc 0 T ×ˢ closedBall (0 : P) R₀) := isCompact_Icc.prod hcomp_P
  obtain ⟨M_ρ, hM_ρ⟩ := hcomp_Z.bddAbove_image hρ_cd.continuous.continuousOn
  have hneP : (closedBall (0 : P) R₀).Nonempty := ⟨0, mem_closedBall_self (le_max_right _ _)⟩
  obtain ⟨z_w, hz_w, hz_w_min⟩ := hcomp_P.exists_isMinOn hneP hw_cont.continuousOn
  obtain ⟨z_wt, hz_wt, hz_wt_min⟩ := hcomp_P.exists_isMinOn hneP hwt_cont.continuousOn
  let m_w : ℝ := w z_w
  let m_wt : ℝ := w_tilde z_wt
  have hm_w_pos : 0 < m_w := hw_pos z_w
  have hm_wt_pos : 0 < m_wt := hwt_pos z_wt
  let g_u : ℝ × P → ℝ := fun p => ρ p / w p.2
  let g_ut : ℝ × P → ℝ := fun p => ρ p / w_tilde p.2
  have hg_u_cont : Continuous g_u := hρ_cd.continuous.div (hw_cont.comp continuous_snd) (fun p => (hw_pos p.2).ne')
  have hg_ut_cont : Continuous g_ut := hρ_cd.continuous.div (hwt_cont.comp continuous_snd) (fun p => (hwt_pos p.2).ne')
  have hg_u_bd : ∀ (t : Icc 0 T) (z : P), 0 ≤ g_u (t.1, z) ∧ g_u (t.1, z) ≤ max M_ρ 0 / m_w := by
    intro t z
    refine ⟨div_nonneg (hρ_nn _) (hw_pos _).le, ?_⟩
    by_cases hz : z ∈ closedBall (0 : P) R₀
    · exact div_le_div₀ (le_max_right _ _) ((hM_ρ ⟨(t.1, z), ⟨t.2, hz⟩, rfl⟩).trans (le_max_left _ _))
        hm_w_pos (hz_w_min hz)
    · have hz' : z ∉ closedBall (0 : P) R := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
      have hgu0 : g_u (t.1, z) = 0 := by dsimp [g_u]; rw [(hsupp (t.1, z) hz').1, zero_div]
      rw [hgu0]
      positivity
  have hg_ut_bd : ∀ (t : Icc 0 T) (z : P), 0 ≤ g_ut (t.1, z) ∧ g_ut (t.1, z) ≤ max M_ρ 0 / m_wt := by
    intro t z
    refine ⟨div_nonneg (hρ_nn _) (hwt_pos _).le, ?_⟩
    by_cases hz : z ∈ closedBall (0 : P) R₀
    · exact div_le_div₀ (le_max_right _ _) ((hM_ρ ⟨(t.1, z), ⟨t.2, hz⟩, rfl⟩).trans (le_max_left _ _))
        hm_wt_pos (hz_wt_min hz)
    · have hz' : z ∉ closedBall (0 : P) R := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
      have hgut0 : g_ut (t.1, z) = 0 := by dsimp [g_ut]; rw [(hsupp (t.1, z) hz').1, zero_div]
      rw [hgut0]
      positivity
  have hν_μ : ∀ t : Icc 0 T, (ν t : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (g_u (t.1, z))) := by
    intro t
    have hgu_m : Measurable (fun z : P => g_u (t.1, z)) :=
      (hg_u_cont.comp (continuous_const.prodMk continuous_id)).measurable
    rw [hν t, show μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) from
        gibbs_prod_stdGaussian_eq_withDensity U hZ,
      ← withDensity_mul _ hw_cont.measurable.ennreal_ofReal hgu_m.ennreal_ofReal]
    refine withDensity_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hw_pos z).le]
    dsimp [g_u]
    rw [mul_div_cancel₀ _ (hw_pos z).ne']
  have hν_μt : ∀ t : Icc 0 T, (ν t : Measure P) = μ_tilde.withDensity (fun z => ENNReal.ofReal (g_ut (t.1, z))) := by
    intro t
    have hμt_eq : μ_tilde = volume.withDensity (fun z : P => ENNReal.ofReal (w_tilde z)) := by
      dsimp [μ_tilde]
      rw [hμtX_eq, stdGaussian_eq_withDensity, prod_withDensity₀
        measurable_stdGaussianPDFReal.aemeasurable.ennreal_ofReal
        measurable_stdGaussianPDFReal.aemeasurable.ennreal_ofReal, ← Measure.volume_eq_prod]
      refine withDensity_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only [Pi.mul_apply, w_tilde]
      exact (ENNReal.ofReal_mul (stdGaussianPDFReal_nonneg _)).symm
    have hgut_m : Measurable (fun z : P => g_ut (t.1, z)) :=
      (hg_ut_cont.comp (continuous_const.prodMk continuous_id)).measurable
    rw [hν t, hμt_eq,
      ← withDensity_mul _ hwt_cont.measurable.ennreal_ofReal hgut_m.ennreal_ofReal]
    refine withDensity_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hwt_pos z).le]
    dsimp [g_ut]
    rw [mul_div_cancel₀ _ (hwt_pos z).ne']
  let C_u : ℝ := (max M_ρ 0 / m_w) * max (Real.log (max M_ρ 0 / m_w)) 0 + 1
  let C_ut : ℝ := (max M_ρ 0 / m_wt) * max (Real.log (max M_ρ 0 / m_wt)) 0 + 1
  have hmul_log_bd : ∀ {B r : ℝ}, 0 ≤ r → r ≤ B → |r * Real.log r| ≤ B * max (Real.log B) 0 + 1 := by
    intro B r hr hrB
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · simp; linarith [mul_nonneg (hr.trans hrB) (le_max_right (Real.log B) 0)]
    · rw [abs_le]
      constructor
      · have hneg : -(1 : ℝ) ≤ r * Real.log r := by
          have h1 := mul_le_mul_log_sub_add_exp (a := r) (b := (-1 : ℝ)) hr
          have h2 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
          linarith
        linarith [mul_nonneg (hr.trans hrB) (le_max_right (Real.log B) 0)]
      · rcases le_or_gt r 1 with hr1 | hr1
        · have hle0 := mul_nonpos_of_nonneg_of_nonpos hr (Real.log_nonpos hr hr1)
          have hnn : 0 ≤ B * max (Real.log B) 0 := mul_nonneg (hr.trans hrB) (le_max_right _ _)
          linarith
        · exact (mul_le_mul hrB ((Real.log_le_log (zero_lt_one.trans hr1) hrB).trans (le_max_left _ _))
            (Real.log_pos hr1).le (hr.trans hrB)).trans (by linarith)
  have hgu_mass : ∀ t : Icc 0 T, ∫ z : P, g_u (t.1, z) ∂μ = 1 := by
    intro t
    have hg_int : Integrable (fun z : P => g_u (t.1, z)) μ := by
      have hgu_m : Measurable (fun z : P => g_u (t.1, z)) :=
        (hg_u_cont.comp (continuous_const.prodMk continuous_id)).measurable
      have h0 : Integrable (fun _ : P => (1 : ℝ)) (ν t : Measure P) := integrable_const 1
      rw [hν_μ t, integrable_withDensity_iff_integrable_smul₀' hgu_m.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h0
      exact h0.congr (Eventually.of_forall fun z => by
        simp [ENNReal.toReal_ofReal (hg_u_bd t z).1, smul_eq_mul])
    have h1 : ENNReal.ofReal (∫ z : P, g_u (t.1, z) ∂μ) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun z => (hg_u_bd t z).1)]
      have h2 : (ν t : Measure P) univ = 1 := measure_univ
      rwa [hν_μ t, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun z => (hg_u_bd t z).1), h1, ENNReal.toReal_one]
  have hgut_mass : ∀ t : Icc 0 T, ∫ z : P, g_ut (t.1, z) ∂μ_tilde = 1 := by
    intro t
    have hg_int : Integrable (fun z : P => g_ut (t.1, z)) μ_tilde := by
      have hgut_m : Measurable (fun z : P => g_ut (t.1, z)) :=
        (hg_ut_cont.comp (continuous_const.prodMk continuous_id)).measurable
      have h0 : Integrable (fun _ : P => (1 : ℝ)) (ν t : Measure P) := integrable_const 1
      rw [hν_μt t, integrable_withDensity_iff_integrable_smul₀' hgut_m.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h0
      exact h0.congr (Eventually.of_forall fun z => by
        simp [ENNReal.toReal_ofReal (hg_ut_bd t z).1, smul_eq_mul])
    have h1 : ENNReal.ofReal (∫ z : P, g_ut (t.1, z) ∂μ_tilde) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun z => (hg_ut_bd t z).1)]
      have h2 : (ν t : Measure P) univ = 1 := measure_univ
      rwa [hν_μt t, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun z => (hg_ut_bd t z).1), h1, ENNReal.toReal_one]
  have hgu_log_int : ∀ t : Icc 0 T, Integrable (fun z : P => g_u (t.1, z) * Real.log (g_u (t.1, z))) μ := by
    intro t
    refine (integrable_const C_u).mono'
      ((Real.continuous_mul_log.comp (hg_u_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact hmul_log_bd (hg_u_bd t z).1 (hg_u_bd t z).2
  have hgut_log_int : ∀ t : Icc 0 T, Integrable (fun z : P => g_ut (t.1, z) * Real.log (g_ut (t.1, z))) μ_tilde := by
    intro t
    refine (integrable_const C_ut).mono'
      ((Real.continuous_mul_log.comp (hg_ut_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact hmul_log_bd (hg_ut_bd t z).1 (hg_ut_bd t z).2
  have hkl_tot_ne : ∀ t : Icc 0 T, klDiv (ν t : Measure P) μ ≠ ⊤ := fun t => by
    have hgu_m : Measurable (fun z : P => g_u (t.1, z)) :=
      (hg_u_cont.comp (continuous_const.prodMk continuous_id)).measurable
    rw [hν_μ t]
    exact (klDiv_withDensity_ofReal_ne_top_iff_integrable hgu_m.aemeasurable
      (Eventually.of_forall fun z => (hg_u_bd t z).1) (hgu_mass t)).mpr (hgu_log_int t)
  have hklt_tot_ne : ∀ t : Icc 0 T, klDiv (ν t : Measure P) μ_tilde ≠ ⊤ := fun t => by
    have hgut_m : Measurable (fun z : P => g_ut (t.1, z)) :=
      (hg_ut_cont.comp (continuous_const.prodMk continuous_id)).measurable
    rw [hν_μt t]
    exact (klDiv_withDensity_ofReal_ne_top_iff_integrable hgut_m.aemeasurable
      (Eventually.of_forall fun z => (hg_ut_bd t z).1) (hgut_mass t)).mpr (hgut_log_int t)
  have hkl_all : ∀ t : Icc 0 T,
      klDiv (ν t : Measure P) μ ≠ ⊤ ∧ klDiv (μ_spatial t : Measure V) μX ≠ ⊤ ∧
      klDiv (ν t : Measure P) μ_tilde ≠ ⊤ ∧ klDiv (μ_spatial t : Measure V) μ_tilde_X ≠ ⊤ := by
    intro t
    have hsp_eq : (μ_spatial t : Measure V) = (ν t : Measure P).fst := by
      rw [hμ_sp t, ProbabilityMeasure.toMeasure_map]; rfl
    have h1 := hkl_tot_ne t
    have h2 := (klDiv_prod_ne_top_iff.mp h1).1
    have h3 := hklt_tot_ne t
    have h4 := (klDiv_prod_ne_top_iff.mp h3).1
    rw [← hsp_eq] at h2 h4
    exact ⟨h1, h2, h3, h4⟩
  have hHt_tot_eq : ∀ t : Icc 0 T,
      H_tot_tilde t = ∫ z : P, g_ut (t.1, z) * Real.log (g_ut (t.1, z)) ∂μ_tilde := by
    intro t
    have hgut_m : Measurable (fun z : P => g_ut (t.1, z)) :=
      (hg_ut_cont.comp (continuous_const.prodMk continuous_id)).measurable
    dsimp [H_tot_tilde]
    rw [hν_μt t]
    exact toReal_klDiv_withDensity_ofReal hgut_m.aemeasurable
      (Eventually.of_forall fun z => (hg_ut_bd t z).1) (hgut_mass t)
      (by simpa [hν_μt t] using hklt_tot_ne t)
  have hHt_tot_cont : Continuous H_tot_tilde := by
    have heq : H_tot_tilde = fun t : Icc 0 T => ∫ z : P, g_ut (t.1, z) * Real.log (g_ut (t.1, z)) ∂μ_tilde :=
      funext hHt_tot_eq
    rw [heq]
    refine continuous_of_dominated (F := fun (t : Icc 0 T) (z : P) => g_ut (t.1, z) * Real.log (g_ut (t.1, z)))
      (fun t => (Real.continuous_mul_log.comp (hg_ut_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (fun t => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact hmul_log_bd (hg_ut_bd t z).1 (hg_ut_bd t z).2)
      (integrable_const C_ut)
      (Eventually.of_forall fun z =>
        Real.continuous_mul_log.comp (hg_ut_cont.comp (continuous_subtype_val.prodMk continuous_const)))
  -- Spatial marginal entropy continuity wrt `μ_tilde_X` and mixture bounds
  let q_ut : Icc 0 T → V → ℝ := fun t x => ∫ v : V, g_ut (t.1, (x, v)) ∂(stdGaussian V)
  have hq_ut_cont : Continuous (fun p : Icc 0 T × V => q_ut p.1 p.2) := by
    refine continuous_of_dominated (F := fun (p : Icc 0 T × V) (v : V) => g_ut (p.1.1, (p.2, v)))
      (fun p => (hg_ut_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (fun p => Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_ut_bd p.1 (p.2, v)).1]
        exact (hg_ut_bd p.1 (p.2, v)).2)
      (integrable_const (max M_ρ 0 / m_wt))
      (Eventually.of_forall fun v =>
        hg_ut_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_snd.prodMk continuous_const)))
  have hq_ut_bd : ∀ (t : Icc 0 T) (x : V), 0 ≤ q_ut t x ∧ q_ut t x ≤ max M_ρ 0 / m_wt := by
    intro t x
    have hint : Integrable (fun v : V => g_ut (t.1, (x, v))) (stdGaussian V) :=
      (integrable_const (max M_ρ 0 / m_wt)).mono'
        ((hg_ut_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
        (Eventually.of_forall fun v => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg_ut_bd t (x, v)).1]
          exact (hg_ut_bd t (x, v)).2)
    refine ⟨integral_nonneg fun v => (hg_ut_bd t (x, v)).1, ?_⟩
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono hint (integrable_const (max M_ρ 0 / m_wt)) fun v => (hg_ut_bd t (x, v)).2
  have hμ_sp_eq : ∀ t : Icc 0 T, (μ_spatial t : Measure V) =
      μ_tilde_X.withDensity (fun x => ENNReal.ofReal (q_ut t x)) := by
    intro t
    have hm := density_marginal_properties
      (hg_ut_cont.comp (continuous_const.prodMk continuous_id)).measurable
      (fun z => (hg_ut_bd t z).1) (hgut_mass t)
    have hsp : (μ_spatial t : Measure V) = (ν t : Measure P).fst := by
      rw [hμ_sp t, ProbabilityMeasure.toMeasure_map]; rfl
    rw [hsp, hν_μt t]
    exact hm.2.2.2
  have hq_ut_mass : ∀ t : Icc 0 T, ∫ x : V, q_ut t x ∂μ_tilde_X = 1 := fun t =>
    (density_marginal_properties
      (hg_ut_cont.comp (continuous_const.prodMk continuous_id)).measurable
      (fun z => (hg_ut_bd t z).1) (hgut_mass t)).2.2.1
  have hHt_x_eq : ∀ t : Icc 0 T,
      H_x_tilde t = ∫ x : V, q_ut t x * Real.log (q_ut t x) ∂μ_tilde_X := by
    intro t
    have hq_m : Measurable (fun x : V => q_ut t x) :=
      (hq_ut_cont.comp (continuous_const.prodMk continuous_id)).measurable
    dsimp [H_x_tilde]
    rw [hμ_sp_eq t]
    exact toReal_klDiv_withDensity_ofReal hq_m.aemeasurable
      (Eventually.of_forall fun x => (hq_ut_bd t x).1) (hq_ut_mass t)
      (by simpa [← hμ_sp_eq t] using (hkl_all t).2.2.2)
  have hHt_x_cont : Continuous H_x_tilde := by
    have heq : H_x_tilde = fun t : Icc 0 T => ∫ x : V, q_ut t x * Real.log (q_ut t x) ∂μ_tilde_X :=
      funext hHt_x_eq
    rw [heq]
    refine continuous_of_dominated (F := fun (t : Icc 0 T) (x : V) => q_ut t x * Real.log (q_ut t x))
      (fun t => (Real.continuous_mul_log.comp (hq_ut_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (fun t => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hmul_log_bd (hq_ut_bd t x).1 (hq_ut_bd t x).2)
      (integrable_const C_ut)
      (Eventually.of_forall fun x =>
        Real.continuous_mul_log.comp (hq_ut_cont.comp (continuous_id.prodMk continuous_const)))
  have hHt_v_cont : Continuous H_v_tilde := hHt_tot_cont.sub hHt_x_cont
  have hHv_eq : ∀ t : Icc 0 T, H_v t = H_v_tilde t := by
    intro t
    have hsp_eq : (ν t : Measure P).fst = (μ_spatial t : Measure V) := by
      rw [hμ_sp t, ProbabilityMeasure.toMeasure_map]; rfl
    have h_u := toReal_klDiv_prod_eq_fst_add (ν := (ν t : Measure P)) (μ := μX) (κ := stdGaussian V)
      (hkl_all t).1
    have h_ut := toReal_klDiv_prod_eq_fst_add (ν := (ν t : Measure P)) (μ := μ_tilde_X) (κ := stdGaussian V)
      (hkl_all t).2.2.1
    rw [hsp_eq] at h_u h_ut
    dsimp [H_v, H_v_tilde, H_tot, H_x, H_tot_tilde, H_x_tilde]
    linarith
  have hmix_bds : ∀ (n : ℕ) (t : Icc 0 T),
      let ν_nt : Measure P := μ_tilde.withDensity (fun z => ENNReal.ofReal (δ_n n + f_n n (t.1, z)))
      let q_nt : V → ℝ := smoothPerturbMarginal (δ_n n) (f_n n) t.1
      let μ_sp_nt : Measure V := μ_tilde_X.withDensity (fun x => ENNReal.ofReal (q_nt x))
      |(klDiv ν_nt μ_tilde).toReal - H_tot_tilde t| ≤
        δ_n n * H_tot_tilde t + |δ_n n * Real.log (δ_n n) + (1 - δ_n n) * Real.log (1 - δ_n n)| ∧
      |(klDiv μ_sp_nt μ_tilde_X).toReal - H_x_tilde t| ≤
        δ_n n * H_x_tilde t + |δ_n n * Real.log (δ_n n) + (1 - δ_n n) * Real.log (1 - δ_n n)| := by
    intro n t ν_nt q_nt μ_sp_nt
    have hδ0 : 0 < δ_n n := by dsimp [δ_n]; positivity
    have hδ1 : δ_n n < 1 := by
      dsimp [δ_n]; rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]
    have htot_eq : ν_nt = μ_tilde.withDensity (fun z => ENNReal.ofReal ((1 - δ_n n) * g_ut (t.1, z) + δ_n n)) := by
      refine withDensity_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp [f_n, g_ut]
      ring_nf
    have hgut_m : Measurable (fun z : P => g_ut (t.1, z)) :=
      (hg_ut_cont.comp (continuous_const.prodMk continuous_id)).measurable
    have htot_m := klDiv_mixture_bounds (μ_ref := μ_tilde) hgut_m.aemeasurable
      (Eventually.of_forall fun z => (hg_ut_bd t z).1) (hgut_mass t)
      (by simpa [hν_μt t] using (hkl_all t).2.2.1) hδ0 hδ1
    dsimp only at htot_m
    rw [← htot_eq, ← hν_μt t] at htot_m
    have hq_eq : μ_sp_nt = μ_tilde_X.withDensity (fun x => ENNReal.ofReal ((1 - δ_n n) * q_ut t x + δ_n n)) := by
      refine withDensity_congr_ae (Eventually.of_forall fun x => ?_)
      have h_int : ∫ v : V, f_n n (t.1, (x, v)) ∂(stdGaussian V) = (1 - δ_n n) * q_ut t x := by
        have hrew : (fun v : V => f_n n (t.1, (x, v))) = fun v => (1 - δ_n n) * g_ut (t.1, (x, v)) := rfl
        rw [hrew, integral_const_mul]
      dsimp [q_nt, smoothPerturbMarginal]
      rw [h_int, add_comm]
    have hq_m : Measurable (fun x : V => q_ut t x) :=
      (hq_ut_cont.comp (continuous_const.prodMk continuous_id)).measurable
    have hx_m := klDiv_mixture_bounds (μ_ref := μ_tilde_X) hq_m.aemeasurable
      (Eventually.of_forall fun x => (hq_ut_bd t x).1) (hq_ut_mass t)
      (by simpa [← hμ_sp_eq t] using (hkl_all t).2.2.2) hδ0 hδ1
    dsimp only at hx_m
    rw [← hq_eq, ← hμ_sp_eq t] at hx_m
    constructor
    · rw [abs_le]
      have hnn : 0 ≤ |δ_n n * Real.log (δ_n n) + (1 - δ_n n) * Real.log (1 - δ_n n)| := abs_nonneg _
      have hsub1 : -(δ_n n * Real.log (δ_n n) + (1 - δ_n n) * Real.log (1 - δ_n n)) ≤
          |δ_n n * Real.log (δ_n n) + (1 - δ_n n) * Real.log (1 - δ_n n)| := neg_le_abs _
      have hδH : 0 ≤ δ_n n * H_tot_tilde t := mul_nonneg hδ0.le ENNReal.toReal_nonneg
      constructor <;> linarith [htot_m.2.1, htot_m.2.2, hδH]
    · rw [abs_le]
      have hnn : 0 ≤ |δ_n n * Real.log (δ_n n) + (1 - δ_n n) * Real.log (1 - δ_n n)| := abs_nonneg _
      have hsub1 : -(δ_n n * Real.log (δ_n n) + (1 - δ_n n) * Real.log (1 - δ_n n)) ≤
          |δ_n n * Real.log (δ_n n) + (1 - δ_n n) * Real.log (1 - δ_n n)| := neg_le_abs _
      have hδH : 0 ≤ δ_n n * H_x_tilde t := mul_nonneg hδ0.le ENNReal.toReal_nonneg
      constructor <;> linarith [hx_m.2.1, hx_m.2.2, hδH]
  -- Potential remainder / reference shift at every `t ∈ Icc 0 T`
  obtain ⟨hU_σ_int, _, hkl_σ_diff⟩ :=
    sigma_integrable_potential_and_stdGaussian_kl hU hZ hμX2 hK hσ2 hσ_ent
  have hσ_diff_rew : H_σ - H_σ_tilde =
      (∫ y : V, (U y - stdGaussianPot y) ∂(σ : Measure V)) +
        Real.log (∫ x : V, Real.exp (-U x)) -
        Real.log (∫ x : V, Real.exp (-stdGaussianPot x)) := by
    dsimp [H_σ, H_σ_tilde]
    simpa only [← hμtX_eq] using hkl_σ_diff
  have hgrad_cd : ContDiff ℝ ∞ (gradient U) :=
    (InnerProductSpace.toDual ℝ V).symm.contDiff.comp ((contDiff_infty_iff_fderiv.mp hU).2)
  have hshift : ∀ t : Icc 0 T,
      ∫ x : V, ⟪x - gradient U x, x - T_opt t x⟫ ∂(μ_spatial t : Measure V) ≤
        (H_tot_tilde t - H_σ_tilde + D t) - (H_tot t - H_σ + K * D t) := by
    intro t
    have hν_null : (ν t : Measure P) (closedBall (0 : P) R₀)ᶜ = 0 := by
      rw [hν t, withDensity_apply _ measurableSet_closedBall.compl,
        ← lintegral_indicator measurableSet_closedBall.compl,
        lintegral_congr (fun z => show (closedBall (0 : P) R₀)ᶜ.indicator
            (fun z => ENNReal.ofReal (ρ (t.1, z))) z = 0 by
          by_cases hz : z ∈ (closedBall (0 : P) R₀)ᶜ
          · have hz' : z ∉ closedBall (0 : P) R := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
            simp [hz, (hsupp (t.1, z) hz').1]
          · simp [hz]),
        lintegral_zero]
    have hsp_eq : (μ_spatial t : Measure V) = (ν t : Measure P).map Prod.fst := by
      rw [hμ_sp t, ProbabilityMeasure.toMeasure_map]
    have h1 : H_tot t = ∫ z : P, ρ (t.1, z) * Real.log (g_u (t.1, z)) := by
      have hgu_m : Measurable (fun z : P => g_u (t.1, z)) :=
        (hg_u_cont.comp (continuous_const.prodMk continuous_id)).measurable
      dsimp [H_tot]
      rw [hν_μ t, toReal_klDiv_withDensity_ofReal hgu_m.aemeasurable
        (Eventually.of_forall fun z => (hg_u_bd t z).1) (hgu_mass t)
        (by simpa [hν_μ t] using (hkl_all t).1)]
      rw [show μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) from
        gibbs_prod_stdGaussian_eq_withDensity U hZ,
        integral_withDensity_eq_integral_toReal_smul₀ hw_cont.measurable.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hw_pos z).le, smul_eq_mul, ← mul_assoc]
      dsimp [g_u]
      rw [mul_div_cancel₀ _ (hw_pos z).ne']
    have h2 : H_tot_tilde t = ∫ z : P, ρ (t.1, z) * Real.log (g_ut (t.1, z)) := by
      rw [hHt_tot_eq t]
      have hμt_eq : μ_tilde = volume.withDensity (fun z : P => ENNReal.ofReal (w_tilde z)) := by
        dsimp [μ_tilde]
        rw [hμtX_eq, stdGaussian_eq_withDensity, prod_withDensity₀
          measurable_stdGaussianPDFReal.aemeasurable.ennreal_ofReal
          measurable_stdGaussianPDFReal.aemeasurable.ennreal_ofReal, ← Measure.volume_eq_prod]
        refine withDensity_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only [Pi.mul_apply, w_tilde]
        exact (ENNReal.ofReal_mul (stdGaussianPDFReal_nonneg _)).symm
      rw [hμt_eq, integral_withDensity_eq_integral_toReal_smul₀
        hwt_cont.measurable.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hwt_pos z).le, smul_eq_mul, ← mul_assoc]
      dsimp [g_ut]
      rw [mul_div_cancel₀ _ (hwt_pos z).ne']
    have hint1 : Integrable (fun z : P => ρ (t.1, z) * Real.log (g_u (t.1, z))) volume := by
      have h0 := hgu_log_int t
      rw [show μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) from
        gibbs_prod_stdGaussian_eq_withDensity U hZ,
        integrable_withDensity_iff_integrable_smul₀' hw_cont.measurable.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h0
      exact h0.congr (Eventually.of_forall fun z => by
        dsimp only
        rw [ENNReal.toReal_ofReal (hw_pos z).le, smul_eq_mul, ← mul_assoc]
        dsimp [g_u]; rw [mul_div_cancel₀ _ (hw_pos z).ne'])
    have hint2 : Integrable (fun z : P => ρ (t.1, z) * Real.log (g_ut (t.1, z))) volume := by
      have h0 := hgut_log_int t
      have hμt_eq : μ_tilde = volume.withDensity (fun z : P => ENNReal.ofReal (w_tilde z)) := by
        dsimp [μ_tilde]
        rw [hμtX_eq, stdGaussian_eq_withDensity, prod_withDensity₀
          measurable_stdGaussianPDFReal.aemeasurable.ennreal_ofReal
          measurable_stdGaussianPDFReal.aemeasurable.ennreal_ofReal, ← Measure.volume_eq_prod]
        refine withDensity_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only [Pi.mul_apply, w_tilde]
        exact (ENNReal.ofReal_mul (stdGaussianPDFReal_nonneg _)).symm
      rw [hμt_eq, integrable_withDensity_iff_integrable_smul₀'
        hwt_cont.measurable.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h0
      exact h0.congr (Eventually.of_forall fun z => by
        dsimp only
        rw [ENNReal.toReal_ofReal (hwt_pos z).le, smul_eq_mul, ← mul_assoc]
        dsimp [g_ut]; rw [mul_div_cancel₀ _ (hwt_pos z).ne'])
    exact compact_comparison_static_shift hU hZ hK hρ_cd hρ_nn
      (fun p hp => (hsupp p (fun h => hp (closedBall_subset_closedBall (le_max_left _ _) h))).1)
      ν t (hν t) hν_null μ_spatial hsp_eq hσ2 (T_opt t) (hT_meas t) (hT_push t) (hT_opt t)
      hU_σ_int (H_tot t) (H_tot_tilde t) H_σ H_σ_tilde hσ_diff_rew hint1 hint2 h1 h2
  have hH_tot_eq : ∀ t : Icc 0 T,
      H_tot t = ∫ z : P, g_u (t.1, z) * Real.log (g_u (t.1, z)) ∂μ := by
    intro t
    have hgu_m : Measurable (fun z : P => g_u (t.1, z)) :=
      (hg_u_cont.comp (continuous_const.prodMk continuous_id)).measurable
    dsimp [H_tot]
    rw [hν_μ t]
    exact toReal_klDiv_withDensity_ofReal hgu_m.aemeasurable
      (Eventually.of_forall fun z => (hg_u_bd t z).1) (hgu_mass t)
      (by simpa [hν_μ t] using (hkl_all t).1)
  have hH_tot_cont : Continuous H_tot := by
    have heq : H_tot = fun t : Icc 0 T => ∫ z : P, g_u (t.1, z) * Real.log (g_u (t.1, z)) ∂μ :=
      funext hH_tot_eq
    rw [heq]
    refine continuous_of_dominated (F := fun (t : Icc 0 T) (z : P) => g_u (t.1, z) * Real.log (g_u (t.1, z)))
      (fun t => (Real.continuous_mul_log.comp (hg_u_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (fun t => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact hmul_log_bd (hg_u_bd t z).1 (hg_u_bd t z).2)
      (integrable_const C_u)
      (Eventually.of_forall fun z =>
        Real.continuous_mul_log.comp (hg_u_cont.comp (continuous_subtype_val.prodMk continuous_const)))
  have hH_v_cont : Continuous H_v := by
    have heq : H_v = H_v_tilde := funext hHv_eq
    rw [heq]
    exact hHt_v_cont
  have hH_x_cont : Continuous H_x := by
    have heq : H_x = fun t => H_tot t - H_v t := funext fun t => by dsimp [H_v]; ring
    rw [heq]
    exact hH_tot_cont.sub hH_v_cont
  -- Convert `hshift` to `∀ᵐ t ∂volume.restrict (Ioo 0 T)` using `haction < ⊤`
  have hact_t : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 T),
      (∫⁻ z : P, (‖F (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ (t, z))) < ⊤ := by
    have hm_div : Measurable (fun p : Z => (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)) :=
      ((measurable_coe_nnreal_ennreal.comp hF_cd.continuous.measurable.nnNorm).pow_const 2).div
        (ENNReal.measurable_ofReal.comp hρ_cd.continuous.measurable)
    have hfin_int : (∫⁻ t : ℝ, (∫⁻ z : P, (‖F (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ (t, z)))
        ∂(volume.restrict (Ioo 0 T))) < ⊤ := by
      rw [← lintegral_prod _ hm_div.aemeasurable]
      rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at haction
      exact haction
    exact ae_lt_top (hm_div.lintegral_prod_right') hfin_int.ne
  have hshift_ae : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 T),
      let ts : Icc 0 T := projIcc 0 T hT.le t
      (H_tot ts - H_σ + K * D ts) - Ctrl ts ≤
        (H_tot_tilde ts - H_σ_tilde + D ts) - Ctrl_tilde ts := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hact_t] with t ht hact_ft
    let ts : Icc 0 T := projIcc 0 T hT.le t
    have hts_val : ts.1 = t := congrArg Subtype.val (projIcc_of_mem hT.le (Ioo_subset_Icc_self ht))
    have hdiff := hshift ts
    have hν_null : (ν ts : Measure P) (closedBall (0 : P) R₀)ᶜ = 0 := by
      rw [hν ts, withDensity_apply _ measurableSet_closedBall.compl,
        ← lintegral_indicator measurableSet_closedBall.compl,
        lintegral_congr (fun z => show (closedBall (0 : P) R₀)ᶜ.indicator
            (fun z => ENNReal.ofReal (ρ (ts.1, z))) z = 0 by
          by_cases hz : z ∈ (closedBall (0 : P) R₀)ᶜ
          · have hz' : z ∉ closedBall (0 : P) R := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
            simp [hz, (hsupp (ts.1, z) hz').1]
          · simp [hz]),
        lintegral_zero]
    have hsp_eq : (μ_spatial ts : Measure V) = (ν ts : Measure P).map Prod.fst := by
      rw [hμ_sp ts, ProbabilityMeasure.toMeasure_map]
    obtain ⟨_, h_diff_ν, _, _⟩ := integrable_sq_diff_of_transport hσ2
      (fun p hp => (hsupp p (fun h => hp (closedBall_subset_closedBall (le_max_left _ _) h))).1)
      ν ts hν_null μ_spatial hsp_eq (T_opt ts) (hT_meas ts) (hT_push ts)
    have h_sqrt_diff_vol : Integrable (fun z : P =>
        ‖Real.sqrt (ρ (ts.1, z)) • (z.1 - T_opt ts z.1)‖ ^ 2) volume := by
      have hm_d : AEStronglyMeasurable (fun z : P =>
          ‖Real.sqrt (ρ (ts.1, z)) • (z.1 - T_opt ts z.1)‖ ^ 2) volume :=
        (((Real.continuous_sqrt.comp (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id))).measurable.smul
          (measurable_fst.sub ((hT_meas ts).comp measurable_fst))).norm.pow_const 2).aestronglyMeasurable
      refine ⟨hm_d, ?_⟩
      have heq_norm : (fun z : P => ‖‖Real.sqrt (ρ (ts.1, z)) • (z.1 - T_opt ts z.1)‖ ^ 2‖ₑ) =
          fun z => ENNReal.ofReal (ρ (ts.1, z)) * ‖z.1 - T_opt ts z.1‖ₑ ^ (2 : ℝ) := by
        funext z
        rw [Real.eNorm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hρ_nn _),
          ENNReal.ofReal_mul (hρ_nn _), ENNReal.rpow_two, ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _)]
      have hρ_m : Measurable (fun z : P => ρ (ts.1, z)) :=
        (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      have hen_m : Measurable (fun z : P => ‖z.1 - T_opt ts z.1‖ₑ ^ (2 : ℝ)) :=
        ((continuous_eNorm.measurable.comp (measurable_fst.sub ((hT_meas ts).comp measurable_fst))).pow_const 2)
      have hwd := lintegral_withDensity_eq_lintegral_mul₀ (μ := volume)
        hρ_m.ennreal_ofReal.aemeasurable hen_m.aemeasurable
      simp only [Pi.mul_apply] at hwd
      change (∫⁻ z : P, ‖‖Real.sqrt (ρ (ts.1, z)) • (z.1 - T_opt ts z.1)‖ ^ 2‖ₑ) < ⊤
      rw [heq_norm, ← hwd, ← hν ts]
      have hfin := h_diff_ν.hasFiniteIntegral
      refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hfin
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        Real.eNorm_of_nonneg (sq_nonneg _)]
    have h_F_sq_vol : Integrable (fun z : P => ‖(Real.sqrt (ρ (ts.1, z)))⁻¹ • F (ts.1, z)‖ ^ 2) volume := by
      have hm_f : Measurable (fun z : P => (Real.sqrt (ρ (ts.1, z)))⁻¹ • F (ts.1, z)) :=
        ((Real.continuous_sqrt.comp (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id))).measurable.inv).smul
          (hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      refine ⟨(hm_f.norm.pow_const 2).aestronglyMeasurable, ?_⟩
      change (∫⁻ z : P, ‖‖(Real.sqrt (ρ (ts.1, z)))⁻¹ • F (ts.1, z)‖ ^ 2‖ₑ) < ⊤
      refine lt_of_le_of_lt (lintegral_mono fun z => ?_) (by rwa [← hts_val] at hact_ft)
      rw [Real.eNorm_of_nonneg (sq_nonneg _)]
      by_cases hρ0 : ρ (ts.1, z) = 0
      · rw [hρ0, Real.sqrt_zero, inv_zero, zero_smul, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
        exact bot_le
      · have hρp : 0 < ρ (ts.1, z) := lt_of_le_of_ne (hρ_nn _) (Ne.symm hρ0)
        have hsq : ‖(Real.sqrt (ρ (ts.1, z)))⁻¹ • F (ts.1, z)‖ ^ 2 = ‖F (ts.1, z)‖ ^ 2 / ρ (ts.1, z) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
            mul_pow, inv_pow, Real.sq_sqrt hρp.le, inv_mul_eq_div]
        rw [hsq, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_div_of_pos hρp,
          ENNReal.ofReal_pow (norm_nonneg _)]
    have hzero_z : ∀ᵐ z : P ∂volume, ρ (ts.1, z) = 0 → F (ts.1, z) = 0 := by
      rw [hts_val]
      have hm_div : Measurable (fun z : P => (‖F (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ (t, z))) :=
        ((measurable_coe_nnreal_ennreal.comp
          (hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable.nnNorm).pow_const 2).div
          (ENNReal.measurable_ofReal.comp
            (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
      filter_upwards [ae_lt_top hm_div hact_ft.ne] with z hz hρ0
      by_contra hFne
      rw [hρ0, ENNReal.ofReal_zero] at hz
      have hpos : (‖F (t, z)‖₊ : ℝ≥0∞) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr (nnNorm_pos.mpr hFne).ne')
      rw [ENNReal.div_zero hpos] at hz
      exact lt_irrefl ⊤ hz
    have hF_int_vol : Integrable (fun z : P => ⟪F (ts.1, z), z.1 - T_opt ts z.1⟫) volume := by
      have hm_in : AEStronglyMeasurable (fun z : P => ⟪F (ts.1, z), z.1 - T_opt ts z.1⟫) volume :=
        (continuous_inner.measurable.comp
          ((hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable.prodMk
            (measurable_fst.sub ((hT_meas ts).comp measurable_fst)))).aestronglyMeasurable
      refine ((h_F_sq_vol.add h_sqrt_diff_vol).div_const 2).mono' hm_in ?_
      filter_upwards [hzero_z] with z hz0
      rw [Real.norm_eq_abs]
      by_cases hρ0 : ρ (ts.1, z) = 0
      · rw [hz0 hρ0, inner_zero_left, abs_zero]
        exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
      · have hρp : 0 < ρ (ts.1, z) := lt_of_le_of_ne (hρ_nn _) (Ne.symm hρ0)
        have hsqrt_pos : Real.sqrt (ρ (ts.1, z)) ≠ 0 := (Real.sqrt_pos.mpr hρp).ne'
        have h_in_eq : ⟪F (ts.1, z), z.1 - T_opt ts z.1⟫ =
            ⟪(Real.sqrt (ρ (ts.1, z)))⁻¹ • F (ts.1, z),
              Real.sqrt (ρ (ts.1, z)) • (z.1 - T_opt ts z.1)⟫ := by
          rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
            inv_mul_cancel₀ hsqrt_pos, one_mul]
        rw [h_in_eq]
        have hcs := abs_real_inner_le_norm
          ((Real.sqrt (ρ (ts.1, z)))⁻¹ • F (ts.1, z))
          (Real.sqrt (ρ (ts.1, z)) • (z.1 - T_opt ts z.1))
        dsimp only [Pi.add_apply]
        exact hcs.trans (by nlinarith [sq_nonneg (‖(Real.sqrt (ρ (ts.1, z)))⁻¹ • F (ts.1, z)‖ -
          ‖Real.sqrt (ρ (ts.1, z)) • (z.1 - T_opt ts z.1)‖)])
    have h_grad_vol : Integrable (fun z : P =>
        ⟪ρ (ts.1, z) • (z.1 - gradient U z.1), z.1 - T_opt ts z.1⟫) volume := by
      have hm_g : AEStronglyMeasurable (fun z : P =>
          ⟪ρ (ts.1, z) • (z.1 - gradient U z.1), z.1 - T_opt ts z.1⟫) volume :=
        (continuous_inner.measurable.comp
          (((hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).smul
            (continuous_fst.sub (hgrad_cd.continuous.comp continuous_fst))).measurable.prodMk
              (measurable_fst.sub ((hT_meas ts).comp measurable_fst)))).aestronglyMeasurable
      have h_ν_eq : Integrable (fun z : P => ⟪z.1 - gradient U z.1, z.1 - T_opt ts z.1⟫)
          (ν ts : Measure P) := by
        have hcomp_V : IsCompact (closedBall (0 : V) R₀) := isCompact_closedBall 0 R₀
        obtain ⟨M_dg, hM_dg⟩ := hcomp_V.bddAbove_image
          ((continuous_id.sub hgrad_cd.continuous).norm.continuousOn)
        have h_ae_V : ∀ᵐ z : P ∂(ν ts : Measure P), z ∈ closedBall (0 : P) R₀ := by
          rw [← compl_compl (closedBall (0 : P) R₀)]
          exact compl_mem_ae_iff.mpr hν_null
        have h_diff1 : Integrable (fun z : P => ‖z.1 - T_opt ts z.1‖) (ν ts : Measure P) :=
          ((integrable_const (1 : ℝ)).add h_diff_ν).mono'
            ((measurable_fst.sub ((hT_meas ts).comp measurable_fst)).norm.aestronglyMeasurable)
            (Eventually.of_forall fun z => by
              dsimp only [Pi.add_apply]
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
              nlinarith [sq_nonneg (‖z.1 - T_opt ts z.1‖ - 1), norm_nonneg (z.1 - T_opt ts z.1)])
        refine (h_diff1.const_mul (max M_dg 0)).mono'
          ((continuous_inner.measurable.comp
            ((continuous_fst.sub (hgrad_cd.continuous.comp continuous_fst)).measurable.prodMk
              (measurable_fst.sub ((hT_meas ts).comp measurable_fst)))).aestronglyMeasurable) ?_
        filter_upwards [h_ae_V] with z hz
        have hz1 : z.1 ∈ closedBall (0 : V) R₀ :=
          mem_closedBall_zero_iff.mpr ((norm_fst_le z).trans (mem_closedBall_zero_iff.mp hz))
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((hM_dg ⟨z.1, hz1, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))
      have hρ_m : Measurable (fun z : P => ρ (ts.1, z)) :=
        (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      rw [hν ts, integrable_withDensity_iff_integrable_smul₀' hρ_m.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h_ν_eq
      exact h_ν_eq.congr (Eventually.of_forall fun z => by
        dsimp only
        rw [ENNReal.toReal_ofReal (hρ_nn _), smul_eq_mul, real_inner_smul_left])
    have h_grad_int_eq : (∫ z : P, ⟪ρ (ts.1, z) • (z.1 - gradient U z.1), z.1 - T_opt ts z.1⟫) =
        ∫ x : V, ⟪x - gradient U x, x - T_opt ts x⟫ ∂(μ_spatial ts : Measure V) := by
      have hρ_m : Measurable (fun z : P => ρ (ts.1, z)) :=
        (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      have hrew : (∫ z : P, ⟪ρ (ts.1, z) • (z.1 - gradient U z.1), z.1 - T_opt ts z.1⟫) =
          ∫ z : P, ⟪z.1 - gradient U z.1, z.1 - T_opt ts z.1⟫ ∂(ν ts : Measure P) := by
        rw [hν ts, integral_withDensity_eq_integral_toReal_smul₀ hρ_m.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (hρ_nn _), smul_eq_mul, real_inner_smul_left]
      have hm_in : AEStronglyMeasurable (fun x : V => ⟪x - gradient U x, x - T_opt ts x⟫)
          ((ν ts : Measure P).map Prod.fst) :=
        ((continuous_id.sub hgrad_cd.continuous).aestronglyMeasurable.inner
          (measurable_id.sub (hT_meas ts)).aestronglyMeasurable)
      rw [hrew, hsp_eq, integral_map measurable_fst.aemeasurable hm_in]
    have hCtrl_eq : Ctrl_tilde ts - Ctrl ts =
        ∫ x : V, ⟪x - gradient U x, x - T_opt ts x⟫ ∂(μ_spatial ts : Measure V) := by
      dsimp [Ctrl_tilde, Ctrl, F_tilde]
      have hrew : (fun z : P => ⟪F (ts.1, z) + ρ (ts.1, z) • (z.1 - gradient U z.1), z.1 - T_opt ts z.1⟫) =
          fun z => ⟪F (ts.1, z), z.1 - T_opt ts z.1⟫ +
            ⟪ρ (ts.1, z) • (z.1 - gradient U z.1), z.1 - T_opt ts z.1⟫ := by
        funext z; exact inner_add_left _ _ _
      rw [hrew, integral_add hF_int_vol h_grad_vol, add_sub_cancel_left, h_grad_int_eq]
    linarith [hdiff, hCtrl_eq]
  exact ⟨hkl_all, hH_tot_cont, hH_x_cont, hH_v_cont, hHt_tot_cont, hHt_x_cont, hHt_v_cont,
    hHv_eq, hmix_bds, hshift_ae⟩

private lemma integral_norm_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x : α, ‖f x‖ * ‖g x‖ ∂μ) ≤
      Real.sqrt (∫ x : α, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x : α, ‖g x‖ ^ 2 ∂μ) := by
  have hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hfg : Integrable (fun x => ‖f x‖ * ‖g x‖) μ := by
    refine ((hf2.add hg2).div_const 2).mono'
      (hf.aestronglyMeasurable.norm.mul hg.aestronglyMeasurable.norm) (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]
  let a : ℝ := ∫ x : α, ‖f x‖ ^ 2 ∂μ
  let b : ℝ := ∫ x : α, ‖g x‖ ^ 2 ∂μ
  let c : ℝ := ∫ x : α, ‖f x‖ * ‖g x‖ ∂μ
  have ha : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
  have hb : 0 ≤ b := integral_nonneg fun _ => sq_nonneg _
  have hc : 0 ≤ c := integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hquad : ∀ s : ℝ, 0 ≤ a - 2 * s * c + s ^ 2 * b := by
    intro s
    have h0 : 0 ≤ ∫ x : α, (‖f x‖ - s * ‖g x‖) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hrew : (fun x : α => (‖f x‖ - s * ‖g x‖) ^ 2) =
        fun x => ‖f x‖ ^ 2 - 2 * s * (‖f x‖ * ‖g x‖) + s ^ 2 * ‖g x‖ ^ 2 := by
      funext x; ring
    have h12 : Integrable (fun x : α => ‖f x‖ ^ 2 - 2 * s * (‖f x‖ * ‖g x‖)) μ :=
      hf2.sub (hfg.const_mul (2 * s))
    have h12_eq : (∫ x : α, ‖f x‖ ^ 2 - 2 * s * (‖f x‖ * ‖g x‖) ∂μ) = a - 2 * s * c := by
      rw [integral_sub hf2 (hfg.const_mul (2 * s)), integral_const_mul]
    have h_eq : (∫ x : α, ‖f x‖ ^ 2 - 2 * s * (‖f x‖ * ‖g x‖) + s ^ 2 * ‖g x‖ ^ 2 ∂μ) =
        a - 2 * s * c + s ^ 2 * b := by
      rw [integral_add h12 (hg2.const_mul (s ^ 2)), h12_eq, integral_const_mul]
    rw [hrew, h_eq] at h0
    exact h0
  rcases eq_or_lt_of_le hb with hb0 | hb_pos
  · have hc0 : c = 0 := by
      by_contra hcne
      have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hcne)
      have hq := hquad ((a + 1) / (2 * c))
      rw [← hb0, mul_zero, add_zero] at hq
      have hcalc : 2 * ((a + 1) / (2 * c)) * c = a + 1 := by field_simp
      linarith
    change c ≤ Real.sqrt a * Real.sqrt b
    rw [hc0]
    positivity
  · have hq := hquad (c / b)
    have hcalc : c ^ 2 ≤ a * b := by
      have hstep : 0 ≤ a - c ^ 2 / b := by
        calc 0 ≤ a - 2 * (c / b) * c + (c / b) ^ 2 * b := hq
          _ = a - c ^ 2 / b := by field_simp; ring
      rw [sub_nonneg, div_le_iff₀ hb_pos] at hstep
      exact hstep
    calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc).symm
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt hcalc
      _ = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b

private lemma integrable_inner_of_memLp_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x : α => ⟪f x, g x⟫) μ := by
  have hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  refine ((hf2.add hg2).div_const 2).mono'
    (continuous_inner.comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
    (Eventually.of_forall fun x => ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (f x) (g x)).trans (by nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)])

private lemma bddAbove_of_tendsto_zero {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hlim : Tendsto a atTop (𝓝 0)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, a n ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 one_pos))
  refine ⟨max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ a),
    zero_le_one.trans (le_max_left _ _), fun n => ?_⟩
  by_cases hn : n < N + 1
  · exact (Finset.le_sup' a (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
  · have hle : N ≤ n := by omega
    have hb := hN n hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha n)] at hb
    exact hb.le.trans (le_max_left _ _)

private lemma sqrt_integral_norm_sq_le_add {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hdiff2 : Integrable (fun x => ‖f x - g x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hf.sub hg).aestronglyMeasurable).mp (hf.sub hg)
  have h_mul_int : Integrable (fun x => ‖f x - g x‖ * ‖g x‖) μ := by
    refine ((hdiff2.add hg2).div_const 2).mono'
      ((hf.sub hg).aestronglyMeasurable.norm.mul hg.aestronglyMeasurable.norm)
      (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc ‖f x - g x‖ * ‖g x‖
        = (2 * ‖f x - g x‖ * ‖g x‖) / 2 := by ring
      _ ≤ (‖f x - g x‖ ^ 2 + ‖g x‖ ^ 2) / 2 :=
          div_le_div_of_nonneg_right (two_mul_le_add_sq ‖f x - g x‖ ‖g x‖) zero_le_two
  have h_cs : (∫ x, ‖f x - g x‖ * ‖g x‖ ∂μ) ≤
      Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) :=
    integral_norm_mul_le_sqrt_mul_sqrt (hf.sub hg) hg
  have h_tri : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤
      (∫ x, ‖f x - g x‖ ^ 2 ∂μ) + 2 * (∫ x, ‖f x - g x‖ * ‖g x‖ ∂μ) + (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    have hdom1 : Integrable (fun x => ‖f x - g x‖ ^ 2 + 2 * (‖f x - g x‖ * ‖g x‖)) μ :=
      hdiff2.add (h_mul_int.const_mul 2)
    have hdom := hdom1.add hg2
    have hm := integral_mono hf2 hdom fun x => by
      dsimp only [Pi.add_apply]
      have h0 : ‖f x‖ ≤ ‖f x - g x‖ + ‖g x‖ := by
        simpa [sub_add_cancel] using norm_add_le (f x - g x) (g x)
      calc ‖f x‖ ^ 2 ≤ (‖f x - g x‖ + ‖g x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
        _ = (‖f x - g x‖ ^ 2 + 2 * (‖f x - g x‖ * ‖g x‖)) + ‖g x‖ ^ 2 := by ring
    have hadd2 : (∫ x, (‖f x - g x‖ ^ 2 + 2 * (‖f x - g x‖ * ‖g x‖)) + ‖g x‖ ^ 2 ∂μ) =
        (∫ x, ‖f x - g x‖ ^ 2 + 2 * (‖f x - g x‖ * ‖g x‖) ∂μ) + (∫ x, ‖g x‖ ^ 2 ∂μ) := by
      simpa only [Pi.add_apply] using integral_add hdom1 hg2
    have hadd1 : (∫ x, ‖f x - g x‖ ^ 2 + 2 * (‖f x - g x‖ * ‖g x‖) ∂μ) =
        (∫ x, ‖f x - g x‖ ^ 2 ∂μ) + 2 * (∫ x, ‖f x - g x‖ * ‖g x‖ ∂μ) := by
      rw [integral_add hdiff2 (h_mul_int.const_mul 2), integral_const_mul]
    calc (∫ x, ‖f x‖ ^ 2 ∂μ)
        ≤ ∫ x, (‖f x - g x‖ ^ 2 + 2 * (‖f x - g x‖ * ‖g x‖)) + ‖g x‖ ^ 2 ∂μ := by
          simpa only [Pi.add_apply] using hm
      _ = (∫ x, ‖f x - g x‖ ^ 2 ∂μ) + 2 * (∫ x, ‖f x - g x‖ * ‖g x‖ ∂μ) + (∫ x, ‖g x‖ ^ 2 ∂μ) := by
          rw [hadd2, hadd1]
  set a := Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ)
  set b := Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)
  have h_sq_tri : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ (a + b) ^ 2 := by
    calc (∫ x, ‖f x‖ ^ 2 ∂μ)
        ≤ (∫ x, ‖f x - g x‖ ^ 2 ∂μ) + 2 * (∫ x, ‖f x - g x‖ * ‖g x‖ ∂μ) + (∫ x, ‖g x‖ ^ 2 ∂μ) := h_tri
      _ ≤ a ^ 2 + 2 * (a * b) + b ^ 2 := by
          rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
            Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
          gcongr
      _ = (a + b) ^ 2 := by ring
  calc Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)
      ≤ Real.sqrt ((a + b) ^ 2) := Real.sqrt_le_sqrt h_sq_tri
    _ = a + b := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma compact_comparison_ctrl_tilde_limit {T : ℝ} (hT : 0 < T) {U : V → ℝ}
    (hU : ContDiff ℝ ∞ U) {ρ : Z → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ p : Z, 0 ≤ ρ p)
    {F : Z → V} (hF_cd : ContDiff ℝ ∞ F) {R : ℝ}
    (_hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → ρ p = 0 ∧ F p = 0)
    (haction : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)) < ⊤)
    (ν : C(Icc 0 T, ProbabilityMeasure P))
    (hν : ∀ t : Icc 0 T, (ν t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ (t.1, z))))
    (μ_spatial : C(Icc 0 T, ProbabilityMeasure V))
    (hsp_def : ∀ t : Icc 0 T, (μ_spatial t : Measure V) = (ν t : Measure P).map Prod.fst)
    (T_opt : Icc 0 T → V → V) (hT_meas : ∀ t : Icc 0 T, Measurable (T_opt t))
    (T_opt_n : ℕ → Icc 0 T → V → V)
    (Hs : ℕ → Icc 0 T × V → V) (H : Icc 0 T × V → V)
    (hHs_sm : ∀ n, StronglyMeasurable (Hs n)) (hH_sm : StronglyMeasurable H)
    (hT_n_ae : ∀ n (t : Icc 0 T), T_opt_n n t =ᵐ[volume] fun x : V => Hs n (t, x))
    (hT_ae : ∀ t : Icc 0 T, T_opt t =ᵐ[(μ_spatial t : Measure V)] fun x : V => H (t, x))
    (hG_lp : MemLp (fun q : ℝ × P2 => (Real.sqrt (ρ (q.1, q.2.ofLp)))⁻¹ •
      (F (q.1, q.2.ofLp) + ρ (q.1, q.2.ofLp) • (q.2.ofLp.1 - gradient U q.2.ofLp.1))) 2
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hG_n_lp : ∀ n : ℕ, MemLp (fun q : ℝ × P2 => (Real.sqrt (((n : ℝ) + 2)⁻¹ *
      (stdGaussianPDFReal q.2.ofLp.1 * stdGaussianPDFReal q.2.ofLp.2) +
      (1 - ((n : ℝ) + 2)⁻¹) * ρ (q.1, q.2.ofLp)))⁻¹ •
      ((1 - ((n : ℝ) + 2)⁻¹) • (F (q.1, q.2.ofLp) + ρ (q.1, q.2.ofLp) • (q.2.ofLp.1 - gradient U q.2.ofLp.1)))) 2
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hG_tendsto : Tendsto (fun n : ℕ => eLpNorm (fun q : ℝ × P2 =>
      (Real.sqrt (((n : ℝ) + 2)⁻¹ * (stdGaussianPDFReal q.2.ofLp.1 * stdGaussianPDFReal q.2.ofLp.2) +
        (1 - ((n : ℝ) + 2)⁻¹) * ρ (q.1, q.2.ofLp)))⁻¹ •
        ((1 - ((n : ℝ) + 2)⁻¹) • (F (q.1, q.2.ofLp) + ρ (q.1, q.2.ofLp) • (q.2.ofLp.1 - gradient U q.2.ofLp.1))) -
      (Real.sqrt (ρ (q.1, q.2.ofLp)))⁻¹ •
        (F (q.1, q.2.ofLp) + ρ (q.1, q.2.ofLp) • (q.2.ofLp.1 - gradient U q.2.ofLp.1))) 2
      ((volume.restrict (Ioo 0 T)).prod volume)) atTop (𝓝 0))
    (hHs_mem : ∀ n : ℕ, MemLp (fun q : ℝ × P2 => Real.sqrt (((n : ℝ) + 2)⁻¹ *
      (stdGaussianPDFReal q.2.ofLp.1 * stdGaussianPDFReal q.2.ofLp.2) +
      (1 - ((n : ℝ) + 2)⁻¹) * ρ (q.1, q.2.ofLp)) • (q.2.fst - Hs n (projIcc 0 T hT.le q.1, q.2.fst))) 2
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hH_mem : MemLp (fun q : ℝ × P2 => Real.sqrt (ρ (q.1, q.2.ofLp)) •
      (q.2.fst - H (projIcc 0 T hT.le q.1, q.2.fst))) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hdisp_tend : Tendsto (fun n : ℕ => eLpNorm (fun q : ℝ × P2 => Real.sqrt (((n : ℝ) + 2)⁻¹ *
      (stdGaussianPDFReal q.2.ofLp.1 * stdGaussianPDFReal q.2.ofLp.2) +
      (1 - ((n : ℝ) + 2)⁻¹) * ρ (q.1, q.2.ofLp)) • (q.2.fst - Hs n (projIcc 0 T hT.le q.1, q.2.fst)) -
      Real.sqrt (ρ (q.1, q.2.ofLp)) • (q.2.fst - H (projIcc 0 T hT.le q.1, q.2.fst))) 2
      ((volume.restrict (Ioo 0 T)).prod volume)) atTop (𝓝 0))
    (Ctrl_n : ℕ → Icc 0 T → ℝ)
    (hCtrl_n_cont : ∀ n, Continuous (Ctrl_n n))
    (hCtrln_phase : ∀ n (t : Icc 0 T), Ctrl_n n t = ∫ z : P,
      ⟪(1 - ((n : ℝ) + 2)⁻¹) • (F (t.1, z) + ρ (t.1, z) • (z.1 - gradient U z.1)), z.1 - T_opt_n n t z.1⟫) :
    IntegrableOn (fun t => ∫ z : P, ⟪F ((projIcc 0 T hT.le t).1, z) +
      ρ ((projIcc 0 T hT.le t).1, z) • (z.1 - gradient U z.1), z.1 - T_opt (projIcc 0 T hT.le t) z.1⟫)
      (Ioo 0 T) volume ∧
    (∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T → (∀ t, 0 ≤ η t) →
      Tendsto (fun n => ∫ t in Ioo 0 T, Ctrl_n n (projIcc 0 T hT.le t) * η t) atTop
        (𝓝 (∫ t in Ioo 0 T, (∫ z : P, ⟪F ((projIcc 0 T hT.le t).1, z) +
          ρ ((projIcc 0 T hT.le t).1, z) • (z.1 - gradient U z.1), z.1 - T_opt (projIcc 0 T hT.le t) z.1⟫) * η t))) := by
  let δ_n : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
  let w_tilde : P → ℝ := fun z => stdGaussianPDFReal z.1 * stdGaussianPDFReal z.2
  let ρ_n : ℕ → Z → ℝ := fun n p => δ_n n * w_tilde p.2 + (1 - δ_n n) * ρ p
  let F_tilde : Z → V := fun p => F p + ρ p • (p.2.1 - gradient U p.2.1)
  let F_n : ℕ → Z → V := fun n p => (1 - δ_n n) • F_tilde p
  let ν_tp2 : Measure (ℝ × P2) := (volume.restrict (Ioo 0 T)).prod volume
  let F_tilde_lp : ℝ × P2 → V := fun q => (Real.sqrt (ρ (q.1, q.2.ofLp)))⁻¹ • F_tilde (q.1, q.2.ofLp)
  let F_n_lp : ℕ → ℝ × P2 → V := fun n q => (Real.sqrt (ρ_n n (q.1, q.2.ofLp)))⁻¹ • F_n n (q.1, q.2.ofLp)
  let D_tilde_lp : ℝ × P2 → V := fun q =>
    Real.sqrt (ρ (q.1, q.2.ofLp)) • (q.2.fst - H (projIcc 0 T hT.le q.1, q.2.fst))
  let D_n_lp : ℕ → ℝ × P2 → V := fun n q =>
    Real.sqrt (ρ_n n (q.1, q.2.ofLp)) • (q.2.fst - Hs n (projIcc 0 T hT.le q.1, q.2.fst))
  let Ctrl_tilde : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪F_tilde (t.1, z), z.1 - T_opt t z.1⟫
  let Ctrl_tilde_ext : ℝ → ℝ := fun t => Ctrl_tilde (projIcc 0 T hT.le t)
  let Ctrl_n_ext : ℕ → ℝ → ℝ := fun n t => Ctrl_n n (projIcc 0 T hT.le t)
  have hw_pos : ∀ z : P, 0 < w_tilde z := fun z => by dsimp [w_tilde, stdGaussianPDFReal]; positivity
  have hgrad_cd : ContDiff ℝ ∞ (gradient U) :=
    (InnerProductSpace.toDual ℝ V).symm.contDiff.comp ((contDiff_infty_iff_fderiv.mp hU).2)
  have hFt_cd : ContDiff ℝ ∞ F_tilde :=
    hF_cd.add (hρ_cd.smul ((contDiff_fst.comp contDiff_snd).sub (hgrad_cd.comp (contDiff_fst.comp contDiff_snd))))
  have hm_toLp : Measurable (WithLp.toLp 2 : P → P2) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous.measurable
  have hm_ofLp : Continuous (WithLp.ofLp : P2 → P) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V V).continuous
  have hprod_int : Integrable (fun q : ℝ × P2 => ⟪F_tilde_lp q, D_tilde_lp q⟫) ν_tp2 :=
    integrable_inner_of_memLp_two hG_lp hH_mem
  have hprod_n_int : ∀ n, Integrable (fun q : ℝ × P2 => ⟪F_n_lp n q, D_n_lp n q⟫) ν_tp2 :=
    fun n => integrable_inner_of_memLp_two (hG_n_lp n) (hHs_mem n)
  have hact_t : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 T),
      (∫⁻ z : P, (‖F (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ (t, z))) < ⊤ := by
    have hm_div : Measurable (fun p : Z => (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)) :=
      ((measurable_coe_nnreal_ennreal.comp hF_cd.continuous.measurable.nnNorm).pow_const 2).div
        (ENNReal.measurable_ofReal.comp hρ_cd.continuous.measurable)
    have hfin_int : (∫⁻ t : ℝ, (∫⁻ z : P, (‖F (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ (t, z)))
        ∂(volume.restrict (Ioo 0 T))) < ⊤ := by
      rw [← lintegral_prod _ hm_div.aemeasurable]
      rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at haction
      exact haction
    exact ae_lt_top (hm_div.lintegral_prod_right') hfin_int.ne
  have h_ae_t_H : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 T),
      (∫ w : P2, ⟪F_tilde_lp (t, w), D_tilde_lp (t, w)⟫) = Ctrl_tilde_ext t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hact_t] with t ht hact_ft
    let ts : Icc 0 T := projIcc 0 T hT.le t
    have hts_val : ts.1 = t := congrArg Subtype.val (projIcc_of_mem hT.le (Ioo_subset_Icc_self ht))
    have hzero_z : ∀ᵐ z : P ∂volume, ρ (t, z) = 0 → F (t, z) = 0 := by
      have hm_div : Measurable (fun z : P => (‖F (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ (t, z))) :=
        ((measurable_coe_nnreal_ennreal.comp
          (hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable.nnNorm).pow_const 2).div
          (ENNReal.measurable_ofReal.comp
            (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
      filter_upwards [ae_lt_top hm_div hact_ft.ne] with z hz hρ0
      by_contra hFne
      rw [hρ0, ENNReal.ofReal_zero] at hz
      have hne : ((‖F (t, z)‖₊ : ℝ≥0∞) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr (nnNorm_pos.mpr hFne).ne')
      rw [ENNReal.div_zero hne] at hz
      exact lt_irrefl ⊤ hz
    have h_null_A : ∀ᵐ z : P ∂volume, T_opt ts z.1 ≠ H (ts, z.1) → ρ (t, z) = 0 := by
      let A : Set V := { x : V | T_opt ts x ≠ H (ts, x) }
      have hA_meas : MeasurableSet A :=
        (measurableSet_eq_fun (hT_meas ts) (hH_sm.measurable.comp (measurable_const.prodMk measurable_id))).compl
      have hμ_A : (μ_spatial ts : Measure V) A = 0 := ae_iff.mp (hT_ae ts)
      have hν_A : (ν ts : Measure P) (Prod.fst ⁻¹' A) = 0 := by
        rwa [hsp_def ts, Measure.map_apply measurable_fst hA_meas] at hμ_A
      have hρ_m : Measurable (fun z : P => ρ (t, z)) :=
        (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      rw [hν ts, hts_val, withDensity_apply _ (measurable_fst hA_meas),
        ← lintegral_indicator (measurable_fst hA_meas),
        lintegral_eq_zero_iff (hρ_m.ennreal_ofReal.indicator (measurable_fst hA_meas))] at hν_A
      filter_upwards [hν_A] with z hz hne
      have hzA : z ∈ Prod.fst ⁻¹' A := hne
      have h0 : ENNReal.ofReal (ρ (t, z)) = 0 := by
        simpa only [Set.indicator_of_mem hzA, Pi.zero_apply] using hz
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp h0) (hρ_nn _)
    have hint_rew : (∫ w : P2, ⟪F_tilde_lp (t, w), D_tilde_lp (t, w)⟫) =
        ∫ z : P, ⟪F_tilde_lp (t, WithLp.toLp 2 z), D_tilde_lp (t, WithLp.toLp 2 z)⟫ := by
      have hm1 : Measurable (fun w : P2 => F_tilde_lp (t, w)) :=
        ((Real.continuous_sqrt.comp (hρ_cd.continuous.comp (continuous_const.prodMk hm_ofLp))).measurable.inv).smul
          (hFt_cd.continuous.comp (continuous_const.prodMk hm_ofLp)).measurable
      have hm2 : Measurable (fun w : P2 => D_tilde_lp (t, w)) :=
        (Real.continuous_sqrt.comp (hρ_cd.continuous.comp (continuous_const.prodMk hm_ofLp))).measurable.smul
          ((WithLp.continuous_fst 2 V V).measurable.sub
            (hH_sm.measurable.comp ((measurable_const : Measurable fun _ : P2 => projIcc 0 T hT.le t).prodMk
              (WithLp.continuous_fst 2 V V).measurable)))
      have hf_m : Measurable (fun w : P2 => ⟪F_tilde_lp (t, w), D_tilde_lp (t, w)⟫) :=
        continuous_inner.measurable.comp (hm1.prodMk hm2)
      conv_lhs => rw [(WithLp.volume_preserving_toLp V V).map_eq.symm]
      rw [integral_map hm_toLp.aemeasurable hf_m.aestronglyMeasurable]
    rw [hint_rew]
    refine integral_congr_ae ?_
    filter_upwards [hzero_z, h_null_A] with z hz0 hzA
    dsimp [F_tilde_lp, D_tilde_lp, Ctrl_tilde_ext, Ctrl_tilde]
    rw [hts_val]
    have hts_eq_t : projIcc 0 T hT.le t = ts := rfl
    change ⟪(Real.sqrt (ρ (t, z)))⁻¹ • F_tilde (t, z),
        Real.sqrt (ρ (t, z)) • (z.1 - H (projIcc 0 T hT.le t, z.1))⟫ =
      ⟪F_tilde (t, z), z.1 - T_opt ts z.1⟫
    rw [hts_eq_t]
    by_cases hρ0 : ρ (t, z) = 0
    · have hFt0 : F_tilde (t, z) = 0 := by
        dsimp [F_tilde]; rw [hz0 hρ0, hρ0, zero_smul, add_zero]
      simp [hFt0]
    · have hρp : 0 < ρ (t, z) := lt_of_le_of_ne (hρ_nn _) (Ne.symm hρ0)
      have hsqrt_pos : Real.sqrt (ρ (t, z)) ≠ 0 := (Real.sqrt_pos.mpr hρp).ne'
      have heq_TH : T_opt ts z.1 = H (ts, z.1) := by
        by_contra hne; exact hρ0 (hzA hne)
      rw [heq_TH, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
        inv_mul_cancel₀ hsqrt_pos, one_mul]
  have h_t_H_n : ∀ n (t : ℝ), t ∈ Ioo 0 T →
      (∫ w : P2, ⟪F_n_lp n (t, w), D_n_lp n (t, w)⟫) = Ctrl_n_ext n t := by
    intro n t ht
    let ts : Icc 0 T := projIcc 0 T hT.le t
    have hts_val : ts.1 = t := congrArg Subtype.val (projIcc_of_mem hT.le (Ioo_subset_Icc_self ht))
    have hint_rew : (∫ w : P2, ⟪F_n_lp n (t, w), D_n_lp n (t, w)⟫) =
        ∫ z : P, ⟪F_n_lp n (t, WithLp.toLp 2 z), D_n_lp n (t, WithLp.toLp 2 z)⟫ := by
      have hw_cd : ContDiff ℝ ∞ w_tilde :=
        (contDiff_stdGaussianPDFReal.comp contDiff_fst).mul (contDiff_stdGaussianPDFReal.comp contDiff_snd)
      have hρn_cd : Continuous (fun z : P => ρ_n n (t, z)) :=
        (continuous_const.mul (hw_cd.continuous.comp hm_ofLp)).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous |>.add
          (continuous_const.mul (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)))
      have hFn_c : Continuous (fun w : P2 => F_n n (t, w.ofLp)) :=
        show Continuous fun w : P2 => (1 - δ_n n) • F_tilde (t, w.ofLp) from
          (hFt_cd.continuous.comp (continuous_const.prodMk hm_ofLp)).const_smul (1 - δ_n n)
      have hm1 : Measurable (fun w : P2 => F_n_lp n (t, w)) :=
        ((Real.continuous_sqrt.comp (hρn_cd.comp hm_ofLp)).measurable.inv).smul hFn_c.measurable
      have hm2 : Measurable (fun w : P2 => D_n_lp n (t, w)) :=
        (Real.continuous_sqrt.comp (hρn_cd.comp hm_ofLp)).measurable.smul
          ((WithLp.continuous_fst 2 V V).measurable.sub
            ((hHs_sm n).measurable.comp ((measurable_const : Measurable fun _ : P2 => projIcc 0 T hT.le t).prodMk
              (WithLp.continuous_fst 2 V V).measurable)))
      have hf_m : Measurable (fun w : P2 => ⟪F_n_lp n (t, w), D_n_lp n (t, w)⟫) :=
        continuous_inner.measurable.comp (hm1.prodMk hm2)
      conv_lhs => rw [(WithLp.volume_preserving_toLp V V).map_eq.symm]
      rw [integral_map hm_toLp.aemeasurable hf_m.aestronglyMeasurable]
    rw [hint_rew, show Ctrl_n_ext n t = Ctrl_n n ts by rfl, hCtrln_phase n ts, hts_val]
    have h_ae_P : ∀ᵐ z : P ∂volume, T_opt_n n ts z.1 = Hs n (ts, z.1) := by
      have h_fst_null : ∀ {A : Set V}, (volume : Measure V) A = 0 → (volume : Measure P) {w : P | w.1 ∈ A} = 0 := by
        intro A hA
        rw [Measure.volume_eq_prod]
        have hset : {w : P | w.1 ∈ A} = A ×ˢ (univ : Set V) := by ext w; simp
        rw [hset, Measure.prod_prod, hA, zero_mul]
      exact ae_iff.mpr (h_fst_null (ae_iff.mp (hT_n_ae n ts)))
    refine integral_congr_ae ?_
    filter_upwards [h_ae_P] with z hz
    change ⟪(Real.sqrt (ρ_n n (t, z)))⁻¹ • F_n n (t, z),
        Real.sqrt (ρ_n n (t, z)) • (z.1 - Hs n (ts, z.1))⟫ =
      ⟪F_n n (t, z), z.1 - T_opt_n n ts z.1⟫
    have hδ0 : 0 < δ_n n := by dsimp [δ_n]; positivity
    have hρ_n_pos : 0 < ρ_n n (t, z) := by
      dsimp [ρ_n]
      have h1m : 0 ≤ 1 - δ_n n := sub_nonneg.mpr
        (by dsimp [δ_n]; rw [inv_le_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith [mul_pos hδ0 (hw_pos z), mul_nonneg h1m (hρ_nn (t, z))]
    have hsqrt_pos : Real.sqrt (ρ_n n (t, z)) ≠ 0 := (Real.sqrt_pos.mpr hρ_n_pos).ne'
    rw [hz, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      inv_mul_cancel₀ hsqrt_pos, one_mul]
  have hCtrl_t_int : IntegrableOn Ctrl_tilde_ext (Ioo 0 T) volume :=
    hprod_int.integral_prod_left.congr h_ae_t_H
  refine ⟨hCtrl_t_int, fun η hη_cd hη_supp hη_sub hη_nn => ?_⟩
  obtain ⟨M_η, hM_η⟩ := isCompact_Icc.bddAbove_image hη_cd.continuous.norm.continuousOn
  let B_η : ℝ := max M_η 0
  have hη_bd : ∀ t ∈ Ioo 0 T, |η t| ≤ B_η := fun t ht => by
    rw [← Real.norm_eq_abs]
    exact (hM_η ⟨t, Ioo_subset_Icc_self ht, rfl⟩).trans (le_max_left _ _)
  have h_diff_eq : ∀ n : ℕ,
      (∫ t in Ioo 0 T, Ctrl_n_ext n t * η t) - (∫ t in Ioo 0 T, Ctrl_tilde_ext t * η t) =
        ∫ q : ℝ × P2, (⟪F_n_lp n q - F_tilde_lp q, D_n_lp n q⟫ +
          ⟪F_tilde_lp q, D_n_lp n q - D_tilde_lp q⟫) * η q.1 ∂ν_tp2 := by
    intro n
    have hc_n : Integrable (fun t : ℝ => Ctrl_n_ext n t * η t) (volume.restrict (Ioo 0 T)) :=
      (((hCtrl_n_cont n).comp continuous_projIcc).mul hη_cd.continuous).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hc_t : Integrable (fun t : ℝ => Ctrl_tilde_ext t * η t) (volume.restrict (Ioo 0 T)) :=
      (hCtrl_t_int.bdd_mul hη_cd.continuous.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioo hη_bd)).congr
        (Eventually.of_forall fun _ => mul_comm _ _)
    rw [← integral_sub hc_n hc_t]
    have hpt_n : (fun t : ℝ => Ctrl_n_ext n t * η t - Ctrl_tilde_ext t * η t) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t => (∫ w : P2, (⟪F_n_lp n (t, w), D_n_lp n (t, w)⟫ -
          ⟪F_tilde_lp (t, w), D_tilde_lp (t, w)⟫) * η t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, h_ae_t_H,
        (hprod_n_int n).prod_right_ae, hprod_int.prod_right_ae] with t ht hH_t hn_t h_t
      rw [← h_t_H_n n t ht, ← hH_t, ← sub_mul, ← integral_sub hn_t h_t, integral_mul_const]
    have h_int_diff_mul : Integrable (fun q : ℝ × P2 =>
        (⟪F_n_lp n q, D_n_lp n q⟫ - ⟪F_tilde_lp q, D_tilde_lp q⟫) * η q.1) ν_tp2 := by
      have h_ae_bd : ∀ᵐ q : ℝ × P2 ∂ν_tp2,
          ‖(⟪F_n_lp n q, D_n_lp n q⟫ - ⟪F_tilde_lp q, D_tilde_lp q⟫) * η q.1‖ ≤
            B_η * ‖⟪F_n_lp n q, D_n_lp n q⟫ - ⟪F_tilde_lp q, D_tilde_lp q⟫‖ := by
        have h_ae_t : ∀ᵐ q : ℝ × P2 ∂ν_tp2, q.1 ∈ Ioo 0 T := by
          change ν_tp2 {q : ℝ × P2 | q.1 ∉ Ioo 0 T} = 0
          have hset : {q : ℝ × P2 | q.1 ∉ Ioo 0 T} = (Ioo 0 T)ᶜ ×ˢ (univ : Set P2) := by ext q; simp
          rw [hset, Measure.prod_prod, Measure.restrict_apply' measurableSet_Ioo, compl_inter_self,
            measure_empty, zero_mul]
        filter_upwards [h_ae_t] with q hqt
        rw [norm_mul, mul_comm, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hη_bd q.1 hqt) (norm_nonneg _)
      refine (((hprod_n_int n).sub hprod_int).norm.const_mul B_η).mono' ?_ h_ae_bd
      exact (((hprod_n_int n).sub hprod_int).aestronglyMeasurable.mul
        (hη_cd.continuous.comp continuous_fst).aestronglyMeasurable)
    rw [integral_congr_ae hpt_n, ← integral_prod _ h_int_diff_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    exact congrArg (· * η q.1) (by rw [inner_sub_left, inner_sub_right]; ring)
  have hnorm_tend : ∀ {g_n : ℕ → ℝ × P2 → V},
      (∀ n, MemLp (g_n n) 2 ν_tp2) →
      Tendsto (fun n => eLpNorm (g_n n) 2 ν_tp2) atTop (𝓝 0) →
      Tendsto (fun n => ∫ q : ℝ × P2, ‖g_n n q‖ ^ 2 ∂ν_tp2) atTop (𝓝 0) := by
    intro g_n hg_n h_eLp
    have h_eq : ∀ n : ℕ, (∫ q : ℝ × P2, ‖g_n n q‖ ^ 2 ∂ν_tp2) =
        (eLpNorm (g_n n) 2 ν_tp2).toReal ^ 2 := by
      intro n
      have hint : Integrable (fun q : ℝ × P2 => ‖g_n n q‖ ^ 2) ν_tp2 :=
        (memLp_two_iff_integrable_sq_norm (hg_n n).aestronglyMeasurable).mp (hg_n n)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (hg_n n).aestronglyMeasurable,
        ENNReal.toReal_ofNat]
      have hlin : (∫⁻ q : ℝ × P2, ‖g_n n q‖ₑ ^ (2 : ℝ) ∂ν_tp2) =
          ENNReal.ofReal (∫ q : ℝ × P2, ‖g_n n q‖ ^ 2 ∂ν_tp2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
        refine lintegral_congr fun q => ?_
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [one_div, hlin, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _)
          (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
        ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _),
        ← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    simp_rw [h_eq]
    have h_toReal : Tendsto (fun n => (eLpNorm (g_n n) 2 ν_tp2).toReal) atTop (𝓝 0) := by
      simpa [ENNReal.toReal_zero, Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_eLp
    simpa using h_toReal.pow 2
  have hF_sq_zero : Tendsto (fun n : ℕ => ∫ q : ℝ × P2, ‖F_n_lp n q - F_tilde_lp q‖ ^ 2 ∂ν_tp2)
      atTop (𝓝 0) :=
    hnorm_tend (fun n => (hG_n_lp n).sub hG_lp) hG_tendsto
  have hD_sq_zero : Tendsto (fun n : ℕ => ∫ q : ℝ × P2, ‖D_n_lp n q - D_tilde_lp q‖ ^ 2 ∂ν_tp2)
      atTop (𝓝 0) :=
    hnorm_tend (fun n => (hHs_mem n).sub hH_mem) hdisp_tend
  have hD_n_sq_bdd : ∃ M_D : ℝ, 0 ≤ M_D ∧ ∀ n : ℕ, Real.sqrt (∫ q : ℝ × P2, ‖D_n_lp n q‖ ^ 2 ∂ν_tp2) ≤ M_D := by
    have h_lim : Tendsto (fun n => Real.sqrt (∫ q : ℝ × P2, ‖D_n_lp n q - D_tilde_lp q‖ ^ 2 ∂ν_tp2))
        atTop (𝓝 0) := by
      simpa [Real.sqrt_zero, Function.comp_def] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hD_sq_zero
    obtain ⟨C₀, hC₀, hC₀_bd⟩ := bddAbove_of_tendsto_zero (fun _ => Real.sqrt_nonneg _) h_lim
    let C₁ : ℝ := Real.sqrt (∫ q : ℝ × P2, ‖D_tilde_lp q‖ ^ 2 ∂ν_tp2)
    refine ⟨C₀ + C₁, add_nonneg hC₀ (Real.sqrt_nonneg _), fun n => ?_⟩
    exact (sqrt_integral_norm_sq_le_add (hHs_mem n) hH_mem).trans (add_le_add_left (hC₀_bd n) C₁)
  obtain ⟨M_D, hM_D, hD_bd⟩ := hD_n_sq_bdd
  let M_F : ℝ := Real.sqrt (∫ q : ℝ × P2, ‖F_tilde_lp q‖ ^ 2 ∂ν_tp2)
  have h_abs_bd : ∀ n : ℕ,
      ‖(∫ t in Ioo 0 T, Ctrl_n_ext n t * η t) - (∫ t in Ioo 0 T, Ctrl_tilde_ext t * η t)‖ ≤
        B_η * (Real.sqrt (∫ q : ℝ × P2, ‖F_n_lp n q - F_tilde_lp q‖ ^ 2 ∂ν_tp2) * M_D +
          M_F * Real.sqrt (∫ q : ℝ × P2, ‖D_n_lp n q - D_tilde_lp q‖ ^ 2 ∂ν_tp2)) := by
    intro n
    rw [h_diff_eq n, Real.norm_eq_abs]
    have h_int_diff_mul : Integrable (fun q : ℝ × P2 =>
        (⟪F_n_lp n q - F_tilde_lp q, D_n_lp n q⟫ + ⟪F_tilde_lp q, D_n_lp n q - D_tilde_lp q⟫) * η q.1)
        ν_tp2 := by
      have h_rew : (fun q : ℝ × P2 =>
          (⟪F_n_lp n q - F_tilde_lp q, D_n_lp n q⟫ + ⟪F_tilde_lp q, D_n_lp n q - D_tilde_lp q⟫) * η q.1) =
          fun q => (⟪F_n_lp n q, D_n_lp n q⟫ - ⟪F_tilde_lp q, D_tilde_lp q⟫) * η q.1 := by
        funext q; exact congrArg (· * η q.1) (by rw [inner_sub_left, inner_sub_right]; ring)
      rw [h_rew]
      have h_ae_bd : ∀ᵐ q : ℝ × P2 ∂ν_tp2,
          ‖(⟪F_n_lp n q, D_n_lp n q⟫ - ⟪F_tilde_lp q, D_tilde_lp q⟫) * η q.1‖ ≤
            B_η * ‖⟪F_n_lp n q, D_n_lp n q⟫ - ⟪F_tilde_lp q, D_tilde_lp q⟫‖ := by
        have h_ae_t : ∀ᵐ q : ℝ × P2 ∂ν_tp2, q.1 ∈ Ioo 0 T := by
          change ν_tp2 {q : ℝ × P2 | q.1 ∉ Ioo 0 T} = 0
          have hset : {q : ℝ × P2 | q.1 ∉ Ioo 0 T} = (Ioo 0 T)ᶜ ×ˢ (univ : Set P2) := by ext q; simp
          rw [hset, Measure.prod_prod, Measure.restrict_apply' measurableSet_Ioo, compl_inter_self,
            measure_empty, zero_mul]
        filter_upwards [h_ae_t] with q hqt
        rw [norm_mul, mul_comm, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hη_bd q.1 hqt) (norm_nonneg _)
      exact (((hprod_n_int n).sub hprod_int).norm.const_mul B_η).mono'
        (((hprod_n_int n).sub hprod_int).aestronglyMeasurable.mul
          (hη_cd.continuous.comp continuous_fst).aestronglyMeasurable) h_ae_bd
    have h_rhs_int1 : Integrable (fun q : ℝ × P2 => ‖F_n_lp n q - F_tilde_lp q‖ * ‖D_n_lp n q‖) ν_tp2 := by
      have h1 := ((memLp_two_iff_integrable_sq_norm ((hG_n_lp n).sub hG_lp).aestronglyMeasurable).mp
        ((hG_n_lp n).sub hG_lp))
      have h2 := ((memLp_two_iff_integrable_sq_norm (hHs_mem n).aestronglyMeasurable).mp (hHs_mem n))
      refine ((h1.add h2).div_const 2).mono'
        (((hG_n_lp n).sub hG_lp).aestronglyMeasurable.norm.mul (hHs_mem n).aestronglyMeasurable.norm)
        (Eventually.of_forall fun q => by
          dsimp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          calc ‖F_n_lp n q - F_tilde_lp q‖ * ‖D_n_lp n q‖
              = (2 * ‖F_n_lp n q - F_tilde_lp q‖ * ‖D_n_lp n q‖) / 2 := by ring
            _ ≤ (‖F_n_lp n q - F_tilde_lp q‖ ^ 2 + ‖D_n_lp n q‖ ^ 2) / 2 :=
                div_le_div_of_nonneg_right
                  (two_mul_le_add_sq ‖F_n_lp n q - F_tilde_lp q‖ ‖D_n_lp n q‖) zero_le_two)
    have h_rhs_int2 : Integrable (fun q : ℝ × P2 => ‖F_tilde_lp q‖ * ‖D_n_lp n q - D_tilde_lp q‖) ν_tp2 := by
      have h1 := ((memLp_two_iff_integrable_sq_norm hG_lp.aestronglyMeasurable).mp hG_lp)
      have h2 := ((memLp_two_iff_integrable_sq_norm ((hHs_mem n).sub hH_mem).aestronglyMeasurable).mp
        ((hHs_mem n).sub hH_mem))
      refine ((h1.add h2).div_const 2).mono'
        (hG_lp.aestronglyMeasurable.norm.mul ((hHs_mem n).sub hH_mem).aestronglyMeasurable.norm)
        (Eventually.of_forall fun q => by
          dsimp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          calc ‖F_tilde_lp q‖ * ‖D_n_lp n q - D_tilde_lp q‖
              = (2 * ‖F_tilde_lp q‖ * ‖D_n_lp n q - D_tilde_lp q‖) / 2 := by ring
            _ ≤ (‖F_tilde_lp q‖ ^ 2 + ‖D_n_lp n q - D_tilde_lp q‖ ^ 2) / 2 :=
                div_le_div_of_nonneg_right
                  (two_mul_le_add_sq ‖F_tilde_lp q‖ ‖D_n_lp n q - D_tilde_lp q‖) zero_le_two)
    have h_ae_bd2 : ∀ᵐ q : ℝ × P2 ∂ν_tp2,
        |(⟪F_n_lp n q - F_tilde_lp q, D_n_lp n q⟫ + ⟪F_tilde_lp q, D_n_lp n q - D_tilde_lp q⟫) * η q.1| ≤
          B_η * (‖F_n_lp n q - F_tilde_lp q‖ * ‖D_n_lp n q‖ +
            ‖F_tilde_lp q‖ * ‖D_n_lp n q - D_tilde_lp q‖) := by
      have h_ae_t : ∀ᵐ q : ℝ × P2 ∂ν_tp2, q.1 ∈ Ioo 0 T := by
        change ν_tp2 {q : ℝ × P2 | q.1 ∉ Ioo 0 T} = 0
        have hset : {q : ℝ × P2 | q.1 ∉ Ioo 0 T} = (Ioo 0 T)ᶜ ×ˢ (univ : Set P2) := by ext q; simp
        rw [hset, Measure.prod_prod, Measure.restrict_apply' measurableSet_Ioo, compl_inter_self,
          measure_empty, zero_mul]
      filter_upwards [h_ae_t] with q hqt
      rw [abs_mul, mul_comm]
      refine mul_le_mul (hη_bd q.1 hqt) ?_ (abs_nonneg _) (le_max_right _ _)
      exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
    have h_int_abs : Integrable (fun q : ℝ × P2 =>
        |(⟪F_n_lp n q - F_tilde_lp q, D_n_lp n q⟫ +
          ⟪F_tilde_lp q, D_n_lp n q - D_tilde_lp q⟫) * η q.1|) ν_tp2 := by
      simpa [Real.norm_eq_abs] using h_int_diff_mul.norm
    have h_mono : |∫ q : ℝ × P2, (⟪F_n_lp n q - F_tilde_lp q, D_n_lp n q⟫ +
          ⟪F_tilde_lp q, D_n_lp n q - D_tilde_lp q⟫) * η q.1 ∂ν_tp2| ≤
        B_η * ((∫ q : ℝ × P2, ‖F_n_lp n q - F_tilde_lp q‖ * ‖D_n_lp n q‖ ∂ν_tp2) +
          (∫ q : ℝ × P2, ‖F_tilde_lp q‖ * ‖D_n_lp n q - D_tilde_lp q‖ ∂ν_tp2)) := by
      have hsum : Integrable (fun q : ℝ × P2 => ‖F_n_lp n q - F_tilde_lp q‖ * ‖D_n_lp n q‖ +
          ‖F_tilde_lp q‖ * ‖D_n_lp n q - D_tilde_lp q‖) ν_tp2 := h_rhs_int1.add h_rhs_int2
      have h1 := abs_integral_le_integral_abs.trans
        (integral_mono_ae h_int_abs (hsum.const_mul B_η) h_ae_bd2)
      rw [integral_const_mul, integral_add h_rhs_int1 h_rhs_int2] at h1
      exact h1
    refine h_mono.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (le_max_right _ _))
    · refine (integral_norm_mul_le_sqrt_mul_sqrt ((hG_n_lp n).sub hG_lp) (hHs_mem n)).trans ?_
      exact mul_le_mul_of_nonneg_left (hD_bd n) (Real.sqrt_nonneg _)
    · exact integral_norm_mul_le_sqrt_mul_sqrt hG_lp ((hHs_mem n).sub hH_mem)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun n => B_η * (Real.sqrt (∫ q : ℝ × P2, ‖F_n_lp n q - F_tilde_lp q‖ ^ 2 ∂ν_tp2) * M_D +
      M_F * Real.sqrt (∫ q : ℝ × P2, ‖D_n_lp n q - D_tilde_lp q‖ ^ 2 ∂ν_tp2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Real.sqrt (∫ q : ℝ × P2, ‖F_n_lp n q - F_tilde_lp q‖ ^ 2 ∂ν_tp2))
        atTop (𝓝 0) := by
      simpa [Real.sqrt_zero, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hF_sq_zero
    have h2 : Tendsto (fun n => Real.sqrt (∫ q : ℝ × P2, ‖D_n_lp n q - D_tilde_lp q‖ ^ 2 ∂ν_tp2))
        atTop (𝓝 0) := by
      simpa [Real.sqrt_zero, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hD_sq_zero
    simpa using tendsto_const_nhds.mul ((h1.mul_const M_D).add (tendsto_const_nhds.mul h2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun _ => norm_nonneg _) h_abs_bd

private lemma compact_comparison_ctrl_integrable {T : ℝ} (hT : 0 < T) {U : V → ℝ}
    (hU : ContDiff ℝ ∞ U) {ρ : Z → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ p : Z, 0 ≤ ρ p)
    {F : Z → V} (hF_cd : ContDiff ℝ ∞ F) {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → ρ p = 0 ∧ F p = 0)
    (haction : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)) < ⊤)
    {σ : ProbabilityMeasure V} (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    (ν : C(Icc 0 T, ProbabilityMeasure P))
    (hν : ∀ t : Icc 0 T, (ν t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ (t.1, z))))
    (μ_spatial : C(Icc 0 T, ProbabilityMeasure V))
    (hsp_def : ∀ t : Icc 0 T, (μ_spatial t : Measure V) = (ν t : Measure P).map Prod.fst)
    (T_opt : Icc 0 T → V → V) (hT_meas : ∀ t : Icc 0 T, Measurable (T_opt t))
    (hT_push : ∀ t : Icc 0 T, (μ_spatial t : Measure V).map (T_opt t) = (σ : Measure V))
    (H : Icc 0 T × V → V) (hH_sm : StronglyMeasurable H)
    (hT_ae : ∀ t : Icc 0 T, T_opt t =ᵐ[(μ_spatial t : Measure V)] fun x : V => H (t, x))
    (hH_mem : MemLp (fun q : ℝ × P2 => Real.sqrt (ρ (q.1, q.2.ofLp)) •
      (q.2.fst - H (projIcc 0 T hT.le q.1, q.2.fst))) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hCtrl_t_int : IntegrableOn (fun t => ∫ z : P, ⟪F ((projIcc 0 T hT.le t).1, z) +
      ρ ((projIcc 0 T hT.le t).1, z) • (z.1 - gradient U z.1), z.1 - T_opt (projIcc 0 T hT.le t) z.1⟫)
      (Ioo 0 T) volume) :
    IntegrableOn (fun t => ∫ z : P, ⟪F ((projIcc 0 T hT.le t).1, z), z.1 - T_opt (projIcc 0 T hT.le t) z.1⟫)
      (Ioo 0 T) volume := by
  let ν_tp2 : Measure (ℝ × P2) := (volume.restrict (Ioo 0 T)).prod volume
  let ρ_lp : ℝ × P2 → ℝ := fun q => ρ (q.1, q.2.ofLp)
  let F_tilde : Z → V := fun p => F p + ρ p • (p.2.1 - gradient U p.2.1)
  let Grad_lp : ℝ × P2 → V := fun q => Real.sqrt (ρ_lp q) • (q.2.fst - gradient U q.2.fst)
  let D_tilde_lp : ℝ × P2 → V := fun q =>
    Real.sqrt (ρ_lp q) • (q.2.fst - H (projIcc 0 T hT.le q.1, q.2.fst))
  let Ctrl : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪F (t.1, z), z.1 - T_opt t z.1⟫
  let Ctrl_ext : ℝ → ℝ := fun t => Ctrl (projIcc 0 T hT.le t)
  let Ctrl_tilde : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪F_tilde (t.1, z), z.1 - T_opt t z.1⟫
  let Ctrl_tilde_ext : ℝ → ℝ := fun t => Ctrl_tilde (projIcc 0 T hT.le t)
  have hgrad_cd : ContDiff ℝ ∞ (gradient U) :=
    (InnerProductSpace.toDual ℝ V).symm.contDiff.comp ((contDiff_infty_iff_fderiv.mp hU).2)
  have hm_toLp : Measurable (WithLp.toLp 2 : P → P2) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous.measurable
  have hm_ofLp : Continuous (WithLp.ofLp : P2 → P) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V V).continuous
  have hGrad_mem : MemLp Grad_lp 2 ν_tp2 := by
    let R₀ : ℝ := max R 0
    have hcomp_V : IsCompact (closedBall (0 : V) R₀) := isCompact_closedBall 0 R₀
    have hcomp_P : IsCompact (closedBall (0 : P) R₀) := isCompact_closedBall 0 R₀
    have hcomp_Z : IsCompact (Icc 0 T ×ˢ closedBall (0 : P) R₀) := isCompact_Icc.prod hcomp_P
    obtain ⟨M_ρ, hM_ρ⟩ := hcomp_Z.bddAbove_image hρ_cd.continuous.continuousOn
    obtain ⟨M_g, hM_g⟩ := hcomp_V.bddAbove_image hgrad_cd.continuous.norm.continuousOn
    let B : ℝ := max M_ρ 0 * (R₀ + max M_g 0) ^ 2
    have hB_nn : 0 ≤ B := by positivity
    let S : Set (ℝ × P2) := Ioo 0 T ×ˢ ((WithLp.ofLp : P2 → P) ⁻¹' closedBall (0 : P) R₀)
    have hS_meas : MeasurableSet S :=
      measurableSet_Ioo.prod (measurableSet_closedBall.preimage hm_ofLp.measurable)
    have hS_fin : ν_tp2 S < ⊤ := by
      dsimp only [ν_tp2, S]
      rw [Measure.prod_prod, Measure.restrict_apply_self,
        (WithLp.volume_preserving_ofLp V V).measure_preimage measurableSet_closedBall.nullMeasurableSet]
      exact ENNReal.mul_lt_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
        measure_closedBall_lt_top
    have hdom : Integrable (S.indicator fun _ : ℝ × P2 => B) ν_tp2 :=
      (integrable_indicator_iff hS_meas).mpr (integrableOn_const hS_fin.ne)
    have hGrad_c : Continuous Grad_lp :=
      (Real.continuous_sqrt.comp (hρ_cd.continuous.comp (continuous_fst.prodMk (hm_ofLp.comp continuous_snd)))).smul
        (((WithLp.continuous_fst 2 V V).comp continuous_snd).sub
          (hgrad_cd.continuous.comp ((WithLp.continuous_fst 2 V V).comp continuous_snd)))
    refine (memLp_two_iff_integrable_sq_norm hGrad_c.aestronglyMeasurable).mpr ?_
    refine hdom.mono' (hGrad_c.norm.pow 2).aestronglyMeasurable ?_
    have h_ae_t : ∀ᵐ q : ℝ × P2 ∂ν_tp2, q.1 ∈ Ioo 0 T := by
      change ν_tp2 {q : ℝ × P2 | q.1 ∉ Ioo 0 T} = 0
      have hset : {q : ℝ × P2 | q.1 ∉ Ioo 0 T} = (Ioo 0 T)ᶜ ×ˢ (univ : Set P2) := by ext q; simp
      rw [hset, Measure.prod_prod, Measure.restrict_apply' measurableSet_Ioo, compl_inter_self,
        measure_empty, zero_mul]
    filter_upwards [h_ae_t] with q hqt
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hρ_nn _)]
    by_cases hqR : q.2.ofLp ∈ closedBall (0 : P) R₀
    · have hqS : q ∈ S := ⟨hqt, hqR⟩
      rw [Set.indicator_of_mem hqS]
      have hρ_le : ρ_lp q ≤ max M_ρ 0 :=
        (hM_ρ ⟨(q.1, q.2.ofLp), ⟨Ioo_subset_Icc_self hqt, hqR⟩, rfl⟩).trans (le_max_left _ _)
      have hx_le : ‖q.2.fst‖ ≤ R₀ := (norm_fst_le q.2.ofLp).trans (mem_closedBall_zero_iff.mp hqR)
      have hg_le : ‖gradient U q.2.fst‖ ≤ max M_g 0 :=
        (hM_g ⟨q.2.fst, mem_closedBall_zero_iff.mpr hx_le, rfl⟩).trans (le_max_left _ _)
      exact mul_le_mul hρ_le (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add hx_le hg_le)) 2) (sq_nonneg _) (by positivity)
    · have hqR' : q.2.ofLp ∉ closedBall (0 : P) R := fun h => hqR (closedBall_subset_closedBall (le_max_left _ _) h)
      change ρ (q.1, q.2.ofLp) * ‖q.2.fst - gradient U q.2.fst‖ ^ 2 ≤ _
      rw [(hsupp (q.1, q.2.ofLp) hqR').1, zero_mul]
      exact Set.indicator_nonneg (fun _ _ => hB_nn) q
  have hGrad_pair_int : Integrable (fun q : ℝ × P2 => ⟪Grad_lp q, D_tilde_lp q⟫) ν_tp2 :=
    integrable_inner_of_memLp_two hGrad_mem hH_mem
  have hGrad_time_int : IntegrableOn (fun t : ℝ => ∫ w : P2, ⟪Grad_lp (t, w), D_tilde_lp (t, w)⟫)
      (Ioo 0 T) volume := hGrad_pair_int.integral_prod_left
  have hact_t : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 T),
      (∫⁻ z : P, (‖F (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ (t, z))) < ⊤ := by
    have hm_div : Measurable (fun p : Z => (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)) :=
      ((measurable_coe_nnreal_ennreal.comp hF_cd.continuous.measurable.nnNorm).pow_const 2).div
        (ENNReal.measurable_ofReal.comp hρ_cd.continuous.measurable)
    have hfin_int : (∫⁻ t : ℝ, (∫⁻ z : P, (‖F (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ (t, z)))
        ∂(volume.restrict (Ioo 0 T))) < ⊤ := by
      rw [← lintegral_prod _ hm_div.aemeasurable]
      rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at haction
      exact haction
    exact ae_lt_top (hm_div.lintegral_prod_right') hfin_int.ne
  have h_ae_sub : (fun t : ℝ => Ctrl_tilde_ext t - ∫ w : P2, ⟪Grad_lp (t, w), D_tilde_lp (t, w)⟫)
      =ᵐ[volume.restrict (Ioo 0 T)] Ctrl_ext := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hact_t] with t ht hact_ft
    let ts : Icc 0 T := projIcc 0 T hT.le t
    have hts_val : ts.1 = t := congrArg Subtype.val (projIcc_of_mem hT.le (Ioo_subset_Icc_self ht))
    have hzero_z : ∀ᵐ z : P ∂volume, ρ (t, z) = 0 → F (t, z) = 0 := by
      have hm_div : Measurable (fun z : P => (‖F (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ (t, z))) :=
        ((measurable_coe_nnreal_ennreal.comp
          (hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable.nnNorm).pow_const 2).div
          (ENNReal.measurable_ofReal.comp
            (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
      filter_upwards [ae_lt_top hm_div hact_ft.ne] with z hz hρ0
      by_contra hFne
      rw [hρ0, ENNReal.ofReal_zero] at hz
      have hne : ((‖F (t, z)‖₊ : ℝ≥0∞) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr (nnNorm_pos.mpr hFne).ne')
      rw [ENNReal.div_zero hne] at hz
      exact lt_irrefl ⊤ hz
    have h_null_A : ∀ᵐ z : P ∂volume, T_opt ts z.1 ≠ H (ts, z.1) → ρ (t, z) = 0 := by
      let A : Set V := { x : V | T_opt ts x ≠ H (ts, x) }
      have hA_meas : MeasurableSet A :=
        (measurableSet_eq_fun (hT_meas ts) (hH_sm.measurable.comp (measurable_const.prodMk measurable_id))).compl
      have hμ_A : (μ_spatial ts : Measure V) A = 0 := ae_iff.mp (hT_ae ts)
      have hν_A : (ν ts : Measure P) (Prod.fst ⁻¹' A) = 0 := by
        rwa [hsp_def ts, Measure.map_apply measurable_fst hA_meas] at hμ_A
      have hρ_m : Measurable (fun z : P => ρ (t, z)) :=
        (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      rw [hν ts, hts_val, withDensity_apply _ (measurable_fst hA_meas),
        ← lintegral_indicator (measurable_fst hA_meas),
        lintegral_eq_zero_iff (hρ_m.ennreal_ofReal.indicator (measurable_fst hA_meas))] at hν_A
      filter_upwards [hν_A] with z hz hne
      have hzA : z ∈ Prod.fst ⁻¹' A := hne
      have h0 : ENNReal.ofReal (ρ (t, z)) = 0 := by
        simpa only [Set.indicator_of_mem hzA, Pi.zero_apply] using hz
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp h0) (hρ_nn _)
    have hG_rew : (∫ w : P2, ⟪Grad_lp (t, w), D_tilde_lp (t, w)⟫) =
        ∫ z : P, ⟪ρ (t, z) • (z.1 - gradient U z.1), z.1 - T_opt ts z.1⟫ := by
      have hmp_rew : (∫ w : P2, ⟪Grad_lp (t, w), D_tilde_lp (t, w)⟫) =
          ∫ z : P, ⟪Grad_lp (t, WithLp.toLp 2 z), D_tilde_lp (t, WithLp.toLp 2 z)⟫ := by
        have hm1 : Measurable (fun w : P2 => Grad_lp (t, w)) :=
          (Real.continuous_sqrt.comp (hρ_cd.continuous.comp (continuous_const.prodMk hm_ofLp))).measurable.smul
            ((WithLp.continuous_fst 2 V V).measurable.sub
              (hgrad_cd.continuous.comp (WithLp.continuous_fst 2 V V)).measurable)
        have hm2 : Measurable (fun w : P2 => D_tilde_lp (t, w)) :=
          (Real.continuous_sqrt.comp (hρ_cd.continuous.comp (continuous_const.prodMk hm_ofLp))).measurable.smul
            ((WithLp.continuous_fst 2 V V).measurable.sub
              (hH_sm.measurable.comp ((measurable_const : Measurable fun _ : P2 => projIcc 0 T hT.le t).prodMk
                (WithLp.continuous_fst 2 V V).measurable)))
        have hf_m : Measurable (fun w : P2 => ⟪Grad_lp (t, w), D_tilde_lp (t, w)⟫) :=
          continuous_inner.measurable.comp (hm1.prodMk hm2)
        conv_lhs => rw [(WithLp.volume_preserving_toLp V V).map_eq.symm]
        rw [integral_map hm_toLp.aemeasurable hf_m.aestronglyMeasurable]
      rw [hmp_rew]
      refine integral_congr_ae ?_
      filter_upwards [h_null_A] with z hzA
      dsimp [Grad_lp, D_tilde_lp, ρ_lp]
      by_cases hρ0 : ρ (t, z) = 0
      · simp [hρ0]
      · have hρp : 0 < ρ (t, z) := lt_of_le_of_ne (hρ_nn _) (Ne.symm hρ0)
        have heq_TH : T_opt ts z.1 = H (ts, z.1) := by by_contra hne; exact hρ0 (hzA hne)
        have hts_eq_t : projIcc 0 T hT.le t = ts := rfl
        rw [hts_eq_t, heq_TH, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
          Real.mul_self_sqrt hρp.le, real_inner_smul_left]
    rw [hG_rew]
    dsimp [Ctrl_tilde_ext, Ctrl_tilde, Ctrl_ext, Ctrl]
    rw [hts_val]
    have hT2_ν : Integrable (fun z : P => ‖T_opt ts z.1‖ ^ 2) (ν ts : Measure P) := by
      have hT2_sp : Integrable (fun x : V => ‖T_opt ts x‖ ^ 2) (μ_spatial ts : Measure V) := by
        have hσ_sq : Integrable (fun y : V => ‖y‖ ^ 2) (σ : Measure V) := by
          refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
          change (∫⁻ y : V, ‖‖y‖ ^ 2‖ₑ ∂(σ : Measure V)) < ⊤
          refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hσ2
          rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
            ofReal_norm, ← ENNReal.rpow_two]
        exact (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
          (hT_meas ts).aemeasurable).mp (by rwa [hT_push ts])
      rwa [hsp_def ts, integrable_map_measure ((hT_meas ts).norm.pow_const 2).aestronglyMeasurable
        measurable_fst.aemeasurable] at hT2_sp
    have h_diff_ν : Integrable (fun z : P => ‖z.1 - T_opt ts z.1‖ ^ 2) (ν ts : Measure P) := by
      let R₀ : ℝ := max R 0
      have hν_null : (ν ts : Measure P) (closedBall (0 : P) R₀)ᶜ = 0 := by
        rw [hν ts, withDensity_apply _ measurableSet_closedBall.compl,
          ← lintegral_indicator measurableSet_closedBall.compl,
          lintegral_congr (fun z => show (closedBall (0 : P) R₀)ᶜ.indicator
              (fun z => ENNReal.ofReal (ρ (ts.1, z))) z = 0 by
            by_cases hz : z ∈ (closedBall (0 : P) R₀)ᶜ
            · have hz' : z ∉ closedBall (0 : P) R := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
              simp [hz, (hsupp (ts.1, z) hz').1]
            · simp [hz]),
          lintegral_zero]
      have hx2 : Integrable (fun z : P => ‖z.1‖ ^ 2) (ν ts : Measure P) := by
        refine (integrable_const (R₀ ^ 2)).mono' ((continuous_norm.pow 2).comp continuous_fst).aestronglyMeasurable ?_
        have hm : ∀ᵐ z : P ∂(ν ts : Measure P), z ∈ closedBall (0 : P) R₀ := by
          rw [← compl_compl (closedBall (0 : P) R₀)]; exact compl_mem_ae_iff.mpr hν_null
        filter_upwards [hm] with z hz
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le z).trans (mem_closedBall_zero_iff.mp hz)) 2
      refine ((hx2.add hT2_ν).const_mul 2).mono'
        ((continuous_fst.measurable.sub ((hT_meas ts).comp measurable_fst)).norm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          dsimp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact norm_sub_sq_le z.1 (T_opt ts z.1))
    have h_sqrt_diff_vol : Integrable (fun z : P =>
        ‖Real.sqrt (ρ (t, z)) • (z.1 - T_opt ts z.1)‖ ^ 2) volume := by
      refine ⟨(((Real.continuous_sqrt.comp (hρ_cd.continuous.comp
        (continuous_const.prodMk continuous_id))).measurable.smul
        (measurable_fst.sub ((hT_meas ts).comp measurable_fst))).norm.pow_const 2).aestronglyMeasurable, ?_⟩
      change (∫⁻ z : P, ‖‖Real.sqrt (ρ (t, z)) • (z.1 - T_opt ts z.1)‖ ^ 2‖ₑ) < ⊤
      have heq_norm : (fun z : P => ‖‖Real.sqrt (ρ (t, z)) • (z.1 - T_opt ts z.1)‖ ^ 2‖ₑ) =
          fun z => ENNReal.ofReal (ρ (t, z)) * ‖z.1 - T_opt ts z.1‖ₑ ^ (2 : ℝ) := by
        funext z
        rw [Real.eNorm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hρ_nn _),
          ENNReal.ofReal_mul (hρ_nn _), ENNReal.rpow_two, ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _)]
      have hρ_m : Measurable (fun z : P => ρ (t, z)) :=
        (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      have hen_m : Measurable (fun z : P => ‖z.1 - T_opt ts z.1‖ₑ ^ (2 : ℝ)) :=
        ((continuous_eNorm.measurable.comp (measurable_fst.sub ((hT_meas ts).comp measurable_fst))).pow_const 2)
      have hwd := lintegral_withDensity_eq_lintegral_mul₀ (μ := volume)
        hρ_m.ennreal_ofReal.aemeasurable hen_m.aemeasurable
      simp only [Pi.mul_apply] at hwd
      rw [heq_norm, ← hwd, ← hts_val, ← hν ts]
      exact lt_of_le_of_lt (lintegral_mono fun z => by
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          Real.eNorm_of_nonneg (sq_nonneg _)]) h_diff_ν.hasFiniteIntegral
    have h_F_sq_vol : Integrable (fun z : P => ‖(Real.sqrt (ρ (t, z)))⁻¹ • F (t, z)‖ ^ 2) volume := by
      refine ⟨((((Real.continuous_sqrt.comp (hρ_cd.continuous.comp
        (continuous_const.prodMk continuous_id))).measurable.inv).smul
        (hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable).norm.pow_const 2).aestronglyMeasurable, ?_⟩
      change (∫⁻ z : P, ‖‖(Real.sqrt (ρ (t, z)))⁻¹ • F (t, z)‖ ^ 2‖ₑ) < ⊤
      refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hact_ft
      rw [Real.eNorm_of_nonneg (sq_nonneg _)]
      by_cases hρ0 : ρ (t, z) = 0
      · rw [hρ0, Real.sqrt_zero, inv_zero, zero_smul, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
        exact bot_le
      · have hρp : 0 < ρ (t, z) := lt_of_le_of_ne (hρ_nn _) (Ne.symm hρ0)
        have hsq : ‖(Real.sqrt (ρ (t, z)))⁻¹ • F (t, z)‖ ^ 2 = ‖F (t, z)‖ ^ 2 / ρ (t, z) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
            mul_pow, inv_pow, Real.sq_sqrt hρp.le, inv_mul_eq_div]
        rw [hsq, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_div_of_pos hρp,
          ENNReal.ofReal_pow (norm_nonneg _)]
    have hF_int_vol : Integrable (fun z : P => ⟪F (t, z), z.1 - T_opt ts z.1⟫) volume := by
      refine ((h_F_sq_vol.add h_sqrt_diff_vol).div_const 2).mono'
        (continuous_inner.measurable.comp
          ((hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable.prodMk
            (measurable_fst.sub ((hT_meas ts).comp measurable_fst)))).aestronglyMeasurable ?_
      filter_upwards [hzero_z] with z hz0
      rw [Real.norm_eq_abs]
      by_cases hρ0 : ρ (t, z) = 0
      · rw [hz0 hρ0, inner_zero_left, abs_zero]
        exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
      · have hρp : 0 < ρ (t, z) := lt_of_le_of_ne (hρ_nn _) (Ne.symm hρ0)
        have hsqrt_pos : Real.sqrt (ρ (t, z)) ≠ 0 := (Real.sqrt_pos.mpr hρp).ne'
        have h_inner_eq : ⟪F (t, z), z.1 - T_opt ts z.1⟫ = ⟪(Real.sqrt (ρ (t, z)))⁻¹ • F (t, z),
            Real.sqrt (ρ (t, z)) • (z.1 - T_opt ts z.1)⟫ := by
          rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
            inv_mul_cancel₀ hsqrt_pos, one_mul]
        rw [h_inner_eq]
        exact (abs_real_inner_le_norm _ _).trans (by
          dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (‖(Real.sqrt (ρ (t, z)))⁻¹ • F (t, z)‖ -
            ‖Real.sqrt (ρ (t, z)) • (z.1 - T_opt ts z.1)‖)])
    have h_grad_vol : Integrable (fun z : P => ⟪ρ (t, z) • (z.1 - gradient U z.1), z.1 - T_opt ts z.1⟫) volume := by
      let R₀ : ℝ := max R 0
      have hcomp_V : IsCompact (closedBall (0 : V) R₀) := isCompact_closedBall 0 R₀
      obtain ⟨M_dg, hM_dg⟩ := hcomp_V.bddAbove_image
        ((continuous_id.sub hgrad_cd.continuous).norm.continuousOn)
      have hν_null : (ν ts : Measure P) (closedBall (0 : P) R₀)ᶜ = 0 := by
        rw [hν ts, withDensity_apply _ measurableSet_closedBall.compl,
          ← lintegral_indicator measurableSet_closedBall.compl,
          lintegral_congr (fun z => show (closedBall (0 : P) R₀)ᶜ.indicator
              (fun z => ENNReal.ofReal (ρ (ts.1, z))) z = 0 by
            by_cases hz : z ∈ (closedBall (0 : P) R₀)ᶜ
            · have hz' : z ∉ closedBall (0 : P) R := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
              simp [hz, (hsupp (ts.1, z) hz').1]
            · simp [hz]),
          lintegral_zero]
      have h_diff1 : Integrable (fun z : P => ‖z.1 - T_opt ts z.1‖) (ν ts : Measure P) :=
        ((integrable_const (1 : ℝ)).add h_diff_ν).mono'
          ((measurable_fst.sub ((hT_meas ts).comp measurable_fst)).norm.aestronglyMeasurable)
          (Eventually.of_forall fun z => by
            dsimp only [Pi.add_apply]
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            exact norm_le_one_add_norm_sq (z.1 - T_opt ts z.1))
      have h_ν_eq : Integrable (fun z : P => ⟪z.1 - gradient U z.1, z.1 - T_opt ts z.1⟫)
          (ν ts : Measure P) := by
        refine (h_diff1.const_mul (max M_dg 0)).mono'
          ((continuous_inner.measurable.comp
            ((continuous_fst.sub (hgrad_cd.continuous.comp continuous_fst)).measurable.prodMk
              (measurable_fst.sub ((hT_meas ts).comp measurable_fst)))).aestronglyMeasurable) ?_
        have hm : ∀ᵐ z : P ∂(ν ts : Measure P), z ∈ closedBall (0 : P) R₀ := by
          rw [← compl_compl (closedBall (0 : P) R₀)]; exact compl_mem_ae_iff.mpr hν_null
        filter_upwards [hm] with z hz
        have hz1 : z.1 ∈ closedBall (0 : V) R₀ :=
          mem_closedBall_zero_iff.mpr ((norm_fst_le z).trans (mem_closedBall_zero_iff.mp hz))
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((hM_dg ⟨z.1, hz1, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))
      have hρ_m : Measurable (fun z : P => ρ (t, z)) :=
        (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      rw [hν ts, hts_val, integrable_withDensity_iff_integrable_smul₀'
        hρ_m.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h_ν_eq
      exact h_ν_eq.congr (Eventually.of_forall fun z => by
        dsimp only
        rw [ENNReal.toReal_ofReal (hρ_nn _), smul_eq_mul, real_inner_smul_left])
    have h_add_rew : (fun z : P => ⟪F_tilde (t, z), z.1 - T_opt ts z.1⟫) =
        fun z => ⟪F (t, z), z.1 - T_opt ts z.1⟫ +
          ⟪ρ (t, z) • (z.1 - gradient U z.1), z.1 - T_opt ts z.1⟫ := by
      funext z; dsimp [F_tilde]; exact inner_add_left _ _ _
    rw [h_add_rew, integral_add hF_int_vol h_grad_vol, add_sub_cancel_right]
  exact (hCtrl_t_int.sub hGrad_time_int).congr h_ae_sub

end ApproximationHelpers

section MainTheorems

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "P2" => WithLp 2 (V × V)
local notation "Z" => ℝ × P

/-- **Lemma 4.3** (`lem:compact-comparison`, `arXiv:2611.04831v2` lines 918–970):
under semiconvexity `∇²U ⪰ K Id` (no upper Hessian bound assumed), any smooth compactly
supported normalized solution `(ρ, F)` of finite quadratic action solving the controlled
continuity equation satisfies the second-order and first-order distributional comparison
inequalities for every `σ ∈ P₂(V)` with finite entropy relative to `μ_X`. -/
theorem compact_comparison {T : ℝ} (hT : 0 < T) {U : V → ℝ}
    (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (hμX2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(gibbsMeasure volume U hZ)) < ⊤)
    {K : ℝ} (hK : ∀ x v : V, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    {ρ : Z → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ p : Z, 0 ≤ ρ p)
    {F : Z → V} (hF_cd : ContDiff ℝ ∞ F) {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → ρ p = 0 ∧ F p = 0)
    (hmass : ∀ t ∈ Icc 0 T, (∫ z : P, ρ (t, z)) = 1)
    (hdiv : HasWeakDivergenceZero ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun p : Z => (ρ p, (ρ p • p.2.2, -(ρ p • gradient U p.2.1) + F p))))
    (haction : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)) < ⊤)
    {σ : ProbabilityMeasure V}
    (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    (hσ_ent : klDiv (σ : Measure V) (gibbsMeasure volume U hZ) ≠ ⊤)
    (ν : C(Icc 0 T, ProbabilityMeasure P))
    (hν : ∀ t : Icc 0 T, (ν t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ (t.1, z))))
    (T_opt : Icc 0 T → V → V)
    (hT_meas : ∀ t : Icc 0 T, Measurable (T_opt t))
    (hT_push : ∀ t : Icc 0 T, ((ν t).map Prod.fst : Measure V).map (T_opt t) = (σ : Measure V))
    (hT_opt : ∀ t : Icc 0 T,
      (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure V)) =
        transportCost 2 ((ν t).map Prod.fst) σ) :
    let μX : Measure V := gibbsMeasure volume U hZ
    let μ : Measure P := μX.prod (stdGaussian V)
    let μ_spatial : C(Icc 0 T, ProbabilityMeasure V) :=
      ⟨fun t => (ν t).map Prod.fst, (ProbabilityMeasure.continuous_map continuous_fst).comp ν.continuous⟩
    let D : Icc 0 T → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 (μ_spatial t) σ).toReal
    let D_ext : ℝ → ℝ := fun t => D (projIcc 0 T hT.le t)
    let C : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t z.1⟫ ∂(ν t : Measure P)
    let C_ext : ℝ → ℝ := fun t => C (projIcc 0 T hT.le t)
    let H_tot : Icc 0 T → ℝ := fun t => (klDiv (ν t : Measure P) μ).toReal
    let H_x : Icc 0 T → ℝ := fun t => (klDiv (μ_spatial t : Measure V) μX).toReal
    let H_v : Icc 0 T → ℝ := fun t => H_tot t - H_x t
    let H_σ : ℝ := (klDiv (σ : Measure V) μX).toReal
    let Ctrl : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪F (t.1, z), z.1 - T_opt t z.1⟫
    let H_tot_ext : ℝ → ℝ := fun t => H_tot (projIcc 0 T hT.le t)
    let H_v_ext : ℝ → ℝ := fun t => H_v (projIcc 0 T hT.le t)
    let Ctrl_ext : ℝ → ℝ := fun t => Ctrl (projIcc 0 T hT.le t)
    Continuous D ∧
    Continuous C ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt D_ext (C_ext t) t) ∧
    (∀ s t : Icc 0 T, D t - D s = ∫ r in s.1..t.1, C_ext r) ∧
    (∀ t : Icc 0 T, klDiv (ν t : Measure P) μ ≠ ⊤ ∧ klDiv (μ_spatial t : Measure V) μX ≠ ⊤) ∧
    Continuous H_tot ∧
    Continuous H_x ∧
    Continuous H_v ∧
    IntegrableOn Ctrl_ext (Ioo 0 T) volume ∧
    (∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      (∀ t, 0 ≤ η t) →
      (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t) +
          (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
        ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t ∧
      -(∫ t in Ioo 0 T, C_ext t * deriv η t) +
          (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
        ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t) := by
  intro μX μ μ_spatial D D_ext C C_ext H_tot H_x H_v H_σ Ctrl H_tot_ext H_v_ext Ctrl_ext
  have hZ_tilde := integrable_exp_neg_stdGaussianPot (d := d)
  let μ_tilde_X : Measure V := gibbsMeasure volume stdGaussianPot hZ_tilde
  let μ_tilde : Measure P := μ_tilde_X.prod (stdGaussian V)
  have hμtX_eq : μ_tilde_X = stdGaussian V := gibbsMeasure_stdGaussianPot_eq hZ_tilde
  have hμX_t_prob : IsProbabilityMeasure μ_tilde_X := isProbabilityMeasure_gibbsMeasure hZ_tilde
  have hμ_t_prob : IsProbabilityMeasure μ_tilde := inferInstance
  have hμtX2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂μ_tilde_X) < ⊤ :=
    gibbsMeasure_stdGaussianPot_moment2 hZ_tilde
  obtain ⟨_, hkl_std_ne, _⟩ :=
    sigma_integrable_potential_and_stdGaussian_kl hU hZ hμX2 hK hσ2 hσ_ent
  have hστ_ent : klDiv (σ : Measure V) μ_tilde_X ≠ ⊤ := by simpa [hμtX_eq] using hkl_std_ne
  -- Build approximating perturbations under `stdGaussianPot`
  let δ_n : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
  let w_tilde : P → ℝ := fun z => stdGaussianPDFReal z.1 * stdGaussianPDFReal z.2
  let F_tilde : Z → V := fun p => F p + ρ p • (p.2.1 - gradient U p.2.1)
  let f_n : ℕ → Z → ℝ := fun n p => (1 - δ_n n) * (ρ p / w_tilde p.2)
  let W_n : ℕ → Z → V := fun n p => (1 - δ_n n) • ((w_tilde p.2)⁻¹ • F_tilde p)
  let ρ_n : ℕ → Z → ℝ := fun n p => δ_n n * w_tilde p.2 + (1 - δ_n n) * ρ p
  let F_n : ℕ → Z → V := fun n p => (1 - δ_n n) • F_tilde p
  have hw_cd : ContDiff ℝ ∞ w_tilde :=
    (contDiff_stdGaussianPDFReal.comp contDiff_fst).mul (contDiff_stdGaussianPDFReal.comp contDiff_snd)
  have hw_pos : ∀ z : P, 0 < w_tilde z := fun z => by dsimp [w_tilde, stdGaussianPDFReal]; positivity
  have hgrad_cd : ContDiff ℝ ∞ (gradient U) :=
    (InnerProductSpace.toDual ℝ V).symm.contDiff.comp ((contDiff_infty_iff_fderiv.mp hU).2)
  have hFt_cd : ContDiff ℝ ∞ F_tilde :=
    hF_cd.add (hρ_cd.smul ((contDiff_fst.comp contDiff_snd).sub (hgrad_cd.comp (contDiff_fst.comp contDiff_snd))))
  have hw_t_mass : ∫ z : P, w_tilde z = 1 := by
    have h1 : (∫ x : V, stdGaussianPDFReal x) = 1 := by
      have h := setIntegral_stdGaussian_eq (ι := Fin d) MeasurableSet.univ (fun _ : V => (1 : ℝ))
      simpa [probReal_univ] using h.symm
    change ∫ z : V × V, stdGaussianPDFReal z.1 * stdGaussianPDFReal z.2 = 1
    rw [Measure.volume_eq_prod, integral_prod_mul, h1, mul_one]
  have hμt_eq : μ_tilde = volume.withDensity (fun z : P => ENNReal.ofReal (w_tilde z)) := by
    dsimp [μ_tilde]
    rw [hμtX_eq, stdGaussian_eq_withDensity, prod_withDensity₀
      measurable_stdGaussianPDFReal.aemeasurable.ennreal_ofReal
      measurable_stdGaussianPDFReal.aemeasurable.ennreal_ofReal, ← Measure.volume_eq_prod]
    refine withDensity_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [Pi.mul_apply, w_tilde]
    exact (ENNReal.ofReal_mul (stdGaussianPDFReal_nonneg _)).symm
  have hreg_n : ∀ n : ℕ, _ := fun n => by
    have hδ_pos : 0 < δ_n n := by dsimp [δ_n]; positivity
    have hδ_lt1 : δ_n n < 1 := by
      dsimp [δ_n]; rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hf_n_cd : ContDiff ℝ ∞ (f_n n) :=
      contDiff_const.mul (hρ_cd.div (hw_cd.comp contDiff_snd) fun p => (hw_pos p.2).ne')
    have hf_n_nn : ∀ p : Z, 0 ≤ f_n n p := fun p =>
      mul_nonneg (sub_nonneg.mpr hδ_lt1.le) (div_nonneg (hρ_nn p) (hw_pos p.2).le)
    have hW_n_cd : ContDiff ℝ ∞ (W_n n) := by
      dsimp only [W_n]
      exact (contDiff_const (c := 1 - δ_n n)).smul
        (((hw_cd.comp contDiff_snd).inv fun p => (hw_pos p.2).ne').smul hFt_cd)
    have hsupp_n : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f_n n p = 0 ∧ W_n n p = 0 := by
      intro p hp
      have h0 := hsupp p hp
      dsimp [f_n, W_n, F_tilde]
      rw [h0.1, h0.2, zero_div, mul_zero, zero_smul, add_zero, smul_zero, smul_zero]
      exact ⟨rfl, rfl⟩
    have hmass_n : ∀ t ∈ Icc 0 T,
        (∫ z : P, (δ_n n + f_n n (t, z)) ∂(μ_tilde_X.prod (stdGaussian V))) = 1 := by
      intro t ht
      have hρt_int : Integrable (fun z : P => ρ (t, z)) volume := by
        have hm_t : Measurable (fun z : P => ρ (t, z)) :=
          (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
        have h0 : Integrable (fun _ : P => (1 : ℝ)) (ν ⟨t, ht⟩ : Measure P) := integrable_const 1
        rw [hν ⟨t, ht⟩, integrable_withDensity_iff_integrable_smul₀'
          hm_t.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h0
        exact h0.congr (Eventually.of_forall fun z => by
          simp [ENNReal.toReal_ofReal (hρ_nn _), smul_eq_mul])
      have hw_t_int : Integrable w_tilde volume := by
        rw [Measure.volume_eq_prod]
        exact MetaMathlibExt.integrable_stdGaussianPDFReal.mul_prod MetaMathlibExt.integrable_stdGaussianPDFReal
      have hm_n : Measurable (fun z : P => δ_n n + f_n n (t, z)) :=
        (continuous_const.add (hf_n_cd.continuous.comp (continuous_const.prodMk continuous_id))).measurable
      change ∫ z : P, (δ_n n + f_n n (t, z)) ∂μ_tilde = 1
      rw [hμt_eq, integral_withDensity_eq_integral_toReal_smul₀ hw_cd.continuous.measurable.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hrew : (fun z : P => (ENNReal.ofReal (w_tilde z)).toReal • (δ_n n + f_n n (t, z))) =
          fun z => δ_n n * w_tilde z + (1 - δ_n n) * ρ (t, z) := by
        funext z
        rw [ENNReal.toReal_ofReal (hw_pos z).le, smul_eq_mul]
        dsimp [f_n]
        field_simp [(hw_pos z).ne']
      rw [hrew, integral_add (hw_t_int.const_mul _) (hρt_int.const_mul _),
        integral_const_mul, integral_const_mul, hw_t_mass, hmass t ht]
      ring
    have hdiv_n := hasWeakDivergenceZero_mix hU hρ_cd hF_cd hdiv (δ := δ_n n)
    exact exists_optimal_map_regular_comparison hT contDiff_stdGaussianPot hZ_tilde hμtX2
      norm_fderiv2_stdGaussianPot_le hessian_stdGaussianPot_ge hδ_pos hf_n_cd hf_n_nn hW_n_cd
      hsupp_n hmass_n hdiv_n hσ2 hστ_ent
  let μ_sp_n : ℕ → C(Icc 0 T, ProbabilityMeasure V) := fun n => Classical.choose (hreg_n n)
  let T_opt_n : ℕ → Icc 0 T → V → V := fun n => Classical.choose (Classical.choose_spec (hreg_n n))
  have hreg_spec : ∀ n : ℕ, _ := fun n => Classical.choose_spec (Classical.choose_spec (hreg_n n))
  have hreg_sp_eq : ∀ n (t : Icc 0 T), (μ_sp_n n t : Measure V) =
      μ_tilde_X.withDensity (fun x => ENNReal.ofReal (smoothPerturbMarginal (δ_n n) (f_n n) t.1 x)) :=
    fun n t => (hreg_spec n).1 t
  have hreg_mom2 : ∀ n (t : Icc 0 T), (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_sp_n n t : Measure V)) < ⊤ :=
    fun n t => (hreg_spec n).2.2.1 t
  have hreg_vol_ac : ∀ n (t : Icc 0 T), (volume : Measure V) ≪ (μ_sp_n n t : Measure V) :=
    fun n t => ((hreg_spec n).2.2.2.1 t).2
  have hreg_T : ∀ n (t : Icc 0 T), Measurable (T_opt_n n t) ∧
      (μ_sp_n n t : Measure V).map (T_opt_n n t) = (σ : Measure V) ∧
      (∫⁻ x : V, edist x (T_opt_n n t x) ^ (2 : ℝ) ∂(μ_sp_n n t : Measure V)) =
        transportCost 2 (μ_sp_n n t) σ :=
    fun n t => (hreg_spec n).2.2.2.2.1 t
  have hreg_Dc : ∀ n : ℕ, Continuous (fun t : Icc 0 T => (1 / 2 : ℝ) * (transportCost 2 (μ_sp_n n t) σ).toReal) :=
    fun n => (hreg_spec n).2.2.2.2.2.1
  have hreg_Cc : ∀ n : ℕ, Continuous (fun t : Icc 0 T =>
      ∫ x : V, ⟪smoothPerturbVel (δ_n n) (f_n n) (t.1, x), x - T_opt_n n t x⟫ ∂(μ_sp_n n t : Measure V)) :=
    fun n => (hreg_spec n).2.2.2.2.2.2.1
  have hreg_D_ftc : ∀ n (s t : Icc 0 T),
      (1 / 2 : ℝ) * (transportCost 2 (μ_sp_n n t) σ).toReal -
        (1 / 2 : ℝ) * (transportCost 2 (μ_sp_n n s) σ).toReal =
      ∫ r in s.1..t.1,
        (fun u : Icc 0 T => ∫ x : V, ⟪smoothPerturbVel (δ_n n) (f_n n) (u.1, x), x - T_opt_n n u x⟫
          ∂(μ_sp_n n u : Measure V)) (projIcc 0 T hT.le r) :=
    fun n s t => (hreg_spec n).2.2.2.2.2.2.2.2.1 s t
  have hreg_Htot_c : ∀ n : ℕ, Continuous (fun t : Icc 0 T =>
      (klDiv (μ_tilde.withDensity (fun z => ENNReal.ofReal (δ_n n + f_n n (t.1, z)))) μ_tilde).toReal) :=
    fun n => (hreg_spec n).2.2.2.2.2.2.2.2.2.2.1
  have hreg_Hv_c : ∀ n : ℕ, Continuous (fun t : Icc 0 T =>
      (klDiv (μ_tilde.withDensity (fun z => ENNReal.ofReal (δ_n n + f_n n (t.1, z)))) μ_tilde).toReal -
        (klDiv (μ_sp_n n t : Measure V) μ_tilde_X).toReal) :=
    fun n => (hreg_spec n).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hreg_Ctrl_c : ∀ n : ℕ, Continuous (fun t : Icc 0 T =>
      ∫ z : P, ⟪W_n n (t.1, z), z.1 - T_opt_n n t z.1⟫ ∂μ_tilde) :=
    fun n => (hreg_spec n).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hreg_ineq : ∀ n (η : ℝ → ℝ), ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      (∀ t, 0 ≤ η t) →
      (∫ t in Ioo 0 T, ((fun u => (1 / 2 : ℝ) * (transportCost 2 (μ_sp_n n u) σ).toReal) (projIcc 0 T hT.le t)) *
          deriv (deriv η) t) +
          (∫ t in Ioo 0 T,
            (((fun u => (klDiv (μ_tilde.withDensity (fun z => ENNReal.ofReal (δ_n n + f_n n (u.1, z)))) μ_tilde).toReal)
                (projIcc 0 T hT.le t) - (klDiv (σ : Measure V) μ_tilde_X).toReal) +
              1 * ((fun u => (1 / 2 : ℝ) * (transportCost 2 (μ_sp_n n u) σ).toReal) (projIcc 0 T hT.le t))) * η t) ≤
        ∫ t in Ioo 0 T, (3 * ((fun u =>
          (klDiv (μ_tilde.withDensity (fun z => ENNReal.ofReal (δ_n n + f_n n (u.1, z)))) μ_tilde).toReal -
            (klDiv (μ_sp_n n u : Measure V) μ_tilde_X).toReal) (projIcc 0 T hT.le t)) +
          ((fun u => ∫ z : P, ⟪W_n n (u.1, z), z.1 - T_opt_n n u z.1⟫ ∂μ_tilde) (projIcc 0 T hT.le t))) * η t ∧
      -(∫ t in Ioo 0 T, ((fun u => ∫ x : V, ⟪smoothPerturbVel (δ_n n) (f_n n) (u.1, x), x - T_opt_n n u x⟫
            ∂(μ_sp_n n u : Measure V)) (projIcc 0 T hT.le t)) * deriv η t) +
          (∫ t in Ioo 0 T,
            (((fun u => (klDiv (μ_tilde.withDensity (fun z => ENNReal.ofReal (δ_n n + f_n n (u.1, z)))) μ_tilde).toReal)
                (projIcc 0 T hT.le t) - (klDiv (σ : Measure V) μ_tilde_X).toReal) +
              1 * ((fun u => (1 / 2 : ℝ) * (transportCost 2 (μ_sp_n n u) σ).toReal) (projIcc 0 T hT.le t))) * η t) ≤
        ∫ t in Ioo 0 T, (3 * ((fun u =>
          (klDiv (μ_tilde.withDensity (fun z => ENNReal.ofReal (δ_n n + f_n n (u.1, z)))) μ_tilde).toReal -
            (klDiv (μ_sp_n n u : Measure V) μ_tilde_X).toReal) (projIcc 0 T hT.le t)) +
          ((fun u => ∫ z : P, ⟪W_n n (u.1, z), z.1 - T_opt_n n u z.1⟫ ∂μ_tilde) (projIcc 0 T hT.le t))) * η t :=
    fun n => (hreg_spec n).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- Construct `ν_n`, uniform `W₂` convergence, `W₂` continuity, second moments
  obtain ⟨ν_n, hν_n_eq, ⟨M_2, hM_2_nn, hmom_ρ_bd, hmom_n_bd⟩, hνn2, hν2, hνn_w2c, hν_w2c, hw2_unif⟩ :=
    compact_comparison_w2_bounds hT hρ_cd hρ_nn (fun p hp => (hsupp p hp).1) hmass ν hν
  -- `L¹` density convergence and `L²` current convergence
  have hρ_tp_int : Integrable (fun q : ℝ × P2 => ρ (q.1, q.2.ofLp))
      ((volume.restrict (Ioo 0 T)).prod volume) :=
    compact_comparison_rho_integrable hρ_cd hρ_nn (fun p hp => (hsupp p hp).1)
  have hρ_n_tp_int : ∀ n : ℕ, Integrable (fun q : ℝ × P2 => ρ_n n (q.1, q.2.ofLp))
      ((volume.restrict (Ioo 0 T)).prod volume) := fun n =>
    compact_comparison_rho_n_integrable hρ_cd hρ_nn (fun p hp => (hsupp p hp).1) n
  have hw_t_int : Integrable w_tilde volume := by
    rw [Measure.volume_eq_prod]
    exact MetaMathlibExt.integrable_stdGaussianPDFReal.mul_prod MetaMathlibExt.integrable_stdGaussianPDFReal
  have hδ_t : Tendsto δ_n atTop (𝓝 0) := by
    simpa [δ_n, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  have hρ_toL1 := compact_comparison_rho_toL1 hρ_cd hρ_nn (fun p hp => (hsupp p hp).1)
    δ_n (fun _ => by positivity) hδ_t w_tilde (fun z => (hw_pos z).le) hw_t_int
    hρ_tp_int hρ_n_tp_int
  obtain ⟨hG_lp, hG_n_lp, hG_tendsto⟩ :=
    compact_comparison_G_L2_convergence hT hU hρ_cd hρ_nn hF_cd hsupp haction
  -- Entropies and reference shift
  obtain ⟨hkl_all, hH_tot_cont, hH_x_cont, hH_v_cont, hHt_tot_cont, hHt_x_cont, hHt_v_cont,
      hHv_eq, hmix_bds, hshift_ae⟩ :=
    compact_comparison_entropies_and_shift hT hU hZ hμX2 hK hρ_cd hρ_nn hF_cd hsupp hmass haction
      ν hν μ_spatial (fun _ => rfl) hσ2 hσ_ent T_opt hT_meas hT_push hT_opt
  -- `ν_lp` and `ν_n_lp` on `P2 = WithLp 2 (V × V)`
  let toLp_cm : ContinuousMap P P2 := ⟨WithLp.toLp 2, (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous⟩
  let ν_lp : C(Icc 0 T, ProbabilityMeasure P2) :=
    ⟨fun t => (ν t).map toLp_cm, (ProbabilityMeasure.continuous_map toLp_cm.continuous).comp ν.continuous⟩
  let ν_n_lp : ℕ → C(Icc 0 T, ProbabilityMeasure P2) := fun n =>
    ⟨fun t => (ν_n n t).map toLp_cm, (ProbabilityMeasure.continuous_map toLp_cm.continuous).comp (ν_n n).continuous⟩
  have hνn_map_fst : ∀ n (t : Icc 0 T), (ν_n_lp n t).map (fun z : P2 => z.fst) = μ_sp_n n t := by
    intro n t
    refine Subtype.ext ?_
    have hsp_eq := hreg_sp_eq n t
    have hf1 : Measurable (fun z : P2 => z.fst) := (WithLp.continuous_fst 2 V V).measurable
    have hf2 : Measurable (toLp_cm : P → P2) := toLp_cm.continuous.measurable
    change (((ν_n n t).map toLp_cm : ProbabilityMeasure P2).map (fun z : P2 => z.fst) : Measure V) = _
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map hf1 hf2]
    have hcomp_fst : ((fun z : P2 => z.fst) ∘ (toLp_cm : P → P2)) = Prod.fst := rfl
    rw [hcomp_fst, hν_n_eq n t]
    have hf_n_cd : ContDiff ℝ ∞ (f_n n) :=
      contDiff_const.mul (hρ_cd.div (hw_cd.comp contDiff_snd) fun p => (hw_pos p.2).ne')
    have hf_n_m : Measurable (fun z : P => δ_n n + f_n n (t.1, z)) :=
      (continuous_const.add (hf_n_cd.continuous.comp (continuous_const.prodMk continuous_id))).measurable
    have hν_tilde : volume.withDensity (fun z : P => ENNReal.ofReal (ρ_n n (t.1, z))) =
        μ_tilde.withDensity (fun z => ENNReal.ofReal (δ_n n + f_n n (t.1, z))) := by
      rw [hμt_eq, ← withDensity_mul _ hw_cd.continuous.measurable.ennreal_ofReal hf_n_m.ennreal_ofReal]
      refine withDensity_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (hw_pos z).le]
      dsimp only [ρ_n, f_n]
      congr 1
      field_simp [(hw_pos z).ne']
    have hf_n_nn' : ∀ z : P, 0 ≤ δ_n n + f_n n (t.1, z) := fun z => by
      dsimp [f_n, δ_n]
      have h1 : 0 ≤ ((n : ℝ) + 2)⁻¹ := by positivity
      have h2 : 0 ≤ (1 - ((n : ℝ) + 2)⁻¹) :=
        sub_nonneg.mpr (by rw [inv_le_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n])
      exact add_nonneg h1 (mul_nonneg h2 (div_nonneg (hρ_nn _) (hw_pos _).le))
    have hf_n_mass' : (∫ z : P, δ_n n + f_n n (t.1, z) ∂μ_tilde) = 1 := by
      have hρt_int : Integrable (fun z : P => ρ (t.1, z)) volume := by
        have hm_t : Measurable (fun z : P => ρ (t.1, z)) :=
          (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
        have h0 : Integrable (fun _ : P => (1 : ℝ)) (ν t : Measure P) := integrable_const 1
        rw [hν t, integrable_withDensity_iff_integrable_smul₀'
          hm_t.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h0
        exact h0.congr (Eventually.of_forall fun z => by
          simp [ENNReal.toReal_ofReal (hρ_nn _), smul_eq_mul])
      have hw_t_int : Integrable w_tilde volume := by
        rw [Measure.volume_eq_prod]
        exact MetaMathlibExt.integrable_stdGaussianPDFReal.mul_prod MetaMathlibExt.integrable_stdGaussianPDFReal
      rw [hμt_eq, integral_withDensity_eq_integral_toReal_smul₀ hw_cd.continuous.measurable.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hrew : (fun z : P => (ENNReal.ofReal (w_tilde z)).toReal • (δ_n n + f_n n (t.1, z))) =
          fun z => δ_n n * w_tilde z + (1 - δ_n n) * ρ (t.1, z) := by
        funext z
        rw [ENNReal.toReal_ofReal (hw_pos z).le, smul_eq_mul]
        dsimp [f_n]
        field_simp [(hw_pos z).ne']
      rw [hrew, integral_add (hw_t_int.const_mul _) (hρt_int.const_mul _),
        integral_const_mul, integral_const_mul, hw_t_mass, hmass t.1 t.2]
      ring
    have hm := density_marginal_properties (μ := μ_tilde_X) (κ := stdGaussian V) hf_n_m hf_n_nn' hf_n_mass'
    change Measure.map Prod.fst (volume.withDensity (fun z : P => ENNReal.ofReal (ρ_n n (t.1, z)))) =
        (μ_sp_n n t : Measure V)
    rw [hν_tilde, hsp_eq]
    have hq_eq : (fun x : V => ∫ y : V, δ_n n + f_n n (t.1, (x, y)) ∂(stdGaussian V)) =
        smoothPerturbMarginal (δ_n n) (f_n n) t.1 := by
      funext x
      dsimp only [smoothPerturbMarginal]
      obtain ⟨M_f, hM_f⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : P) (max R 0))).bddAbove_image
        hf_n_cd.continuous.norm.continuousOn
      have hf_int : Integrable (fun v : V => f_n n (t.1, (x, v))) (stdGaussian V) := by
        refine (integrable_const (max M_f 0)).mono'
          (hf_n_cd.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable
          (Eventually.of_forall fun v => ?_)
        by_cases hv : (x, v) ∈ closedBall (0 : P) (max R 0)
        · exact (hM_f ⟨(t.1, (x, v)), ⟨t.2, hv⟩, rfl⟩).trans (le_max_left _ _)
        · have hv' : (x, v) ∉ closedBall (0 : P) R := fun h => hv (closedBall_subset_closedBall (le_max_left _ _) h)
          dsimp [f_n]; rw [(hsupp (t.1, (x, v)) hv').1, zero_div, mul_zero, abs_zero]
          exact le_max_right _ _
      rw [integral_add (integrable_const _) hf_int, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← hq_eq, ← Measure.fst]
    exact hm.2.2.2
  have hν_map_fst : ∀ t : Icc 0 T, (ν_lp t).map (fun z : P2 => z.fst) = μ_spatial t := by
    intro t
    refine Subtype.ext ?_
    have hf1 : Measurable (fun z : P2 => z.fst) := (WithLp.continuous_fst 2 V V).measurable
    have hf2 : Measurable (toLp_cm : P → P2) := toLp_cm.continuous.measurable
    change (((ν t).map toLp_cm : ProbabilityMeasure P2).map (fun z : P2 => z.fst) : Measure V) = _
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map hf1 hf2]
    have hcomp_fst : ((fun z : P2 => z.fst) ∘ (toLp_cm : P → P2)) = Prod.fst := rfl
    rw [hcomp_fst]
    rfl
  -- Pull out `RegularComparison` results for each `n`
  let D_n : ℕ → Icc 0 T → ℝ := fun n t => (1 / 2 : ℝ) * (transportCost 2 (μ_sp_n n t) σ).toReal
  let D_n_ext : ℕ → ℝ → ℝ := fun n t => D_n n (projIcc 0 T hT.le t)
  let C_n : ℕ → Icc 0 T → ℝ := fun n t =>
    ∫ x : V, ⟪smoothPerturbVel (δ_n n) (f_n n) (t.1, x), x - T_opt_n n t x⟫ ∂(μ_sp_n n t : Measure V)
  let C_n_ext : ℕ → ℝ → ℝ := fun n t => C_n n (projIcc 0 T hT.le t)
  let H_tot_n : ℕ → Icc 0 T → ℝ := fun n t =>
    (klDiv (μ_tilde.withDensity (fun z => ENNReal.ofReal (δ_n n + f_n n (t.1, z)))) μ_tilde).toReal
  let H_x_n : ℕ → Icc 0 T → ℝ := fun n t => (klDiv (μ_sp_n n t : Measure V) μ_tilde_X).toReal
  let H_v_n : ℕ → Icc 0 T → ℝ := fun n t => H_tot_n n t - H_x_n n t
  let H_σ_tilde : ℝ := (klDiv (σ : Measure V) μ_tilde_X).toReal
  let Ctrl_n : ℕ → Icc 0 T → ℝ := fun n t => ∫ z : P, ⟪W_n n (t.1, z), z.1 - T_opt_n n t z.1⟫ ∂μ_tilde
  let H_tot_n_ext : ℕ → ℝ → ℝ := fun n t => H_tot_n n (projIcc 0 T hT.le t)
  let H_v_n_ext : ℕ → ℝ → ℝ := fun n t => H_v_n n (projIcc 0 T hT.le t)
  let Ctrl_n_ext : ℕ → ℝ → ℝ := fun n t => Ctrl_n n (projIcc 0 T hT.le t)
  -- Identify `C_n n t = ∫ z : P, ⟪z.2, z.1 - T_opt_n n t z.1⟫ ∂(ν_n n t)` and `Ctrl_n n t = ∫ z : P, ⟪F_n n (t.1, z), ...⟫`
  have hCn_phase : ∀ n (t : Icc 0 T),
      C_n n t = ∫ z : P, ⟪z.2, z.1 - T_opt_n n t z.1⟫ ∂(ν_n n t : Measure P) := by
    intro n t
    have hδ_pos : 0 < δ_n n := by dsimp [δ_n]; positivity
    have hδ_lt1 : δ_n n < 1 := by
      dsimp [δ_n]; rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hf_n_cd : ContDiff ℝ ∞ (f_n n) :=
      contDiff_const.mul (hρ_cd.div (hw_cd.comp contDiff_snd) fun p => (hw_pos p.2).ne')
    have hf_n_nn : ∀ p : Z, 0 ≤ f_n n p := fun p =>
      mul_nonneg (sub_nonneg.mpr hδ_lt1.le) (div_nonneg (hρ_nn p) (hw_pos p.2).le)
    have hsupp_n : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → f_n n p = 0 := by
      intro p hp; dsimp [f_n]; rw [(hsupp p hp).1, zero_div, mul_zero]
    have hT_int : Integrable (fun x : V => ‖x - T_opt_n n t x‖) (μ_sp_n n t : Measure V) := by
      have hx2 : Integrable (fun x : V => ‖x‖ ^ 2) (μ_sp_n n t : Measure V) := by
        refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
        change (∫⁻ x : V, ‖‖x‖ ^ 2‖ₑ ∂(μ_sp_n n t : Measure V)) < ⊤
        refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (hreg_mom2 n t)
        rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm, ← ENNReal.rpow_two]
      have hT2 : Integrable (fun x : V => ‖T_opt_n n t x‖ ^ 2) (μ_sp_n n t : Measure V) := by
        have hσ_sq : Integrable (fun y : V => ‖y‖ ^ 2) (σ : Measure V) := by
          refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
          change (∫⁻ y : V, ‖‖y‖ ^ 2‖ₑ ∂(σ : Measure V)) < ⊤
          refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hσ2
          rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
            ofReal_norm, ← ENNReal.rpow_two]
        exact (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
          (hreg_T n t).1.aemeasurable).mp (by rwa [(hreg_T n t).2.1])
      refine ((integrable_const (1 : ℝ)).add ((hx2.add hT2).const_mul 2)).mono'
        ((measurable_id.sub (hreg_T n t).1).norm.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have h1 : ‖x - T_opt_n n t x‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖T_opt_n n t x‖ ^ 2) :=
        norm_sub_sq_le x (T_opt_n n t x)
      have h2 := norm_le_one_add_norm_sq (x - T_opt_n n t x)
      linarith [h1, h2]
    have hν_rew : (ν_n n t : Measure P) = volume.withDensity (fun z : P => ENNReal.ofReal
        (((Real.exp (-stdGaussianPot z.1) / ∫ y : V, Real.exp (-stdGaussianPot y)) *
          stdGaussianPDFReal z.2) * (δ_n n + f_n n (t.1, z)))) := by
      rw [hν_n_eq n t]
      refine withDensity_congr_ae (Eventually.of_forall fun z => ?_)
      refine congrArg ENNReal.ofReal ?_
      rw [div_integral_stdGaussianPot_eq z.1]
      dsimp only [ρ_n, f_n, w_tilde]
      have hne : stdGaussianPDFReal z.1 * stdGaussianPDFReal z.2 ≠ 0 := by
        simpa [w_tilde] using (hw_pos z).ne'
      calc δ_n n * (stdGaussianPDFReal z.1 * stdGaussianPDFReal z.2) + (1 - δ_n n) * ρ (t.1, z)
          = (stdGaussianPDFReal z.1 * stdGaussianPDFReal z.2) * δ_n n +
              (1 - δ_n n) * (ρ (t.1, z) / (stdGaussianPDFReal z.1 * stdGaussianPDFReal z.2) *
                (stdGaussianPDFReal z.1 * stdGaussianPDFReal z.2)) := by
            rw [div_mul_cancel₀ _ hne, mul_comm (δ_n n)]
        _ = (stdGaussianPDFReal z.1 * stdGaussianPDFReal z.2) *
              (δ_n n + (1 - δ_n n) * (ρ (t.1, z) / (stdGaussianPDFReal z.1 * stdGaussianPDFReal z.2))) := by
            ring
    exact regular_comparison_wasserstein_current_eq hT.le contDiff_stdGaussianPot hZ_tilde
      hδ_pos hf_n_cd hf_n_nn hsupp_n (μ_sp_n n) (hreg_sp_eq n) t (ν_n n t : Measure P) hν_rew
      (T_opt_n n t) (hreg_T n t).1 hT_int
  have hCtrln_phase : ∀ n (t : Icc 0 T),
      Ctrl_n n t = ∫ z : P, ⟪F_n n (t.1, z), z.1 - T_opt_n n t z.1⟫ := by
    intro n t
    dsimp [Ctrl_n]
    rw [hμt_eq, integral_withDensity_eq_integral_toReal_smul₀ hw_cd.continuous.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hw_pos z).le, smul_eq_mul, ← real_inner_smul_left]
    congr 1
    dsimp [W_n, F_n]
    rw [smul_comm (w_tilde z) (1 - δ_n n), smul_smul, smul_smul, mul_assoc,
      mul_inv_cancel₀ (hw_pos z).ne', mul_one]
  -- Pointwise convergence of `D_n n t → D t` and `C_n n t → C t` (plus `Continuous C` and `D_ftc`)
  have hν_lp_ac : ∀ t : Icc 0 T, ((ν_lp t).map (fun z : P2 => z.fst) : Measure V) ≪ volume := by
    intro t
    refine spatial_marginal_absolutelyContinuous_of_phase (ν_lp t) ?_
    have hρ_m : Measurable (fun z : P => ρ (t.1, z)) :=
      (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    change (ν t : Measure P).map (WithLp.toLp 2) ≪ volume
    rw [hν t, map_toLp_withDensity_eq (fun z : P => ρ (t.1, z)) hρ_m]
    exact withDensity_absolutelyContinuous _ _
  have hνn_lp_ac : ∀ n (t : Icc 0 T), ((ν_n_lp n t).map (fun z : P2 => z.fst) : Measure V) ≪ volume := by
    intro n t
    refine spatial_marginal_absolutelyContinuous_of_phase (ν_n_lp n t) ?_
    have hρn_m : Measurable (fun z : P => ρ_n n (t.1, z)) :=
      ((continuous_const.mul hw_cd.continuous).add
        (continuous_const.mul (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)))).measurable
    change (ν_n n t : Measure P).map (WithLp.toLp 2) ≪ volume
    rw [hν_n_eq n t, map_toLp_withDensity_eq (fun z : P => ρ_n n (t.1, z)) hρn_m]
    exact withDensity_absolutelyContinuous _ _
  have hC_cont : Continuous C := by
    rw [continuous_iff_seqContinuous]
    intro t_k t ht_lim
    obtain ⟨_, _, _, _, _, _, hstab⟩ := (SpaceTimeHWI.Paper.transport_stability σ hσ2).1
      (fun k => ν_lp (t_k k)) (ν_lp t) (fun k => hν2 (t_k k)) (hν2 t)
      (fun k => hν_lp_ac (t_k k)) (hν_lp_ac t) ((hν_w2c t).comp ht_lim)
    obtain ⟨_, _, _, hfin⟩ := hstab (fun k => T_opt (t_k k)) (T_opt t)
      (fun k => hT_meas (t_k k)) (hT_meas t)
      (fun k => by rw [hν_map_fst]; exact ⟨hT_push (t_k k), hT_opt (t_k k)⟩)
      (by rw [hν_map_fst]; exact ⟨hT_push t, hT_opt t⟩)
    have hint_rew : ∀ r : Icc 0 T,
        (∫ w : P2, ⟪w.snd, w.fst - T_opt r w.fst⟫ ∂(ν_lp r : Measure P2)) = C r := by
      intro r
      have hm_toLp : Measurable (WithLp.toLp 2 : P → P2) := toLp_cm.continuous.measurable
      have hm_in : Measurable (fun w : P2 => ⟪w.snd, w.fst - T_opt r w.fst⟫) :=
        continuous_inner.measurable.comp
          ((by fun_prop : Measurable fun w : P2 => w.snd).prodMk
            ((by fun_prop : Measurable fun w : P2 => w.fst).sub
              ((hT_meas r).comp (by fun_prop : Measurable fun w : P2 => w.fst))))
      change ∫ w : P2, ⟪w.snd, w.fst - T_opt r w.fst⟫ ∂((ν r : Measure P).map (WithLp.toLp 2)) = _
      rw [integral_map hm_toLp.aemeasurable hm_in.aestronglyMeasurable]
      rfl
    exact hfin.congr' (Eventually.of_forall fun k => hint_rew (t_k k)) |>.trans (by rw [hint_rew t])
  have hCn_tend : ∀ t : Icc 0 T, Tendsto (fun n => C_n n t) atTop (𝓝 (C t)) := by
    intro t
    have hw2_t : Tendsto (fun n => wasserstein 2 (ν_n_lp n t) (ν_lp t)) atTop (𝓝 0) := by
      have hle : ∀ n : ℕ, wasserstein 2 (ν_n_lp n t) (ν_lp t) ≤
          ⨆ s : Icc 0 T, wasserstein 2 (ν_n_lp n s) (ν_lp s) :=
        fun n => le_iSup (fun s : Icc 0 T => wasserstein 2 (ν_n_lp n s) (ν_lp s)) t
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw2_unif (fun _ => bot_le) hle
    obtain ⟨_, _, _, _, _, _, hstab⟩ := (SpaceTimeHWI.Paper.transport_stability σ hσ2).1
      (fun n => ν_n_lp n t) (ν_lp t) (fun n => hνn2 n t) (hν2 t)
      (fun n => hνn_lp_ac n t) (hν_lp_ac t) hw2_t
    obtain ⟨_, _, _, hfin⟩ := hstab (fun n => T_opt_n n t) (T_opt t)
      (fun n => (hreg_T n t).1) (hT_meas t)
      (fun n => by
        rw [hνn_map_fst]
        exact ⟨(hreg_T n t).2.1, (hreg_T n t).2.2⟩)
      (by rw [hν_map_fst]; exact ⟨hT_push t, hT_opt t⟩)
    have hint_n : ∀ n : ℕ,
        (∫ w : P2, ⟪w.snd, w.fst - T_opt_n n t w.fst⟫ ∂(ν_n_lp n t : Measure P2)) = C_n n t := by
      intro n
      have hm_toLp : Measurable (WithLp.toLp 2 : P → P2) := toLp_cm.continuous.measurable
      have hm_in : Measurable (fun w : P2 => ⟪w.snd, w.fst - T_opt_n n t w.fst⟫) :=
        continuous_inner.measurable.comp
          ((by fun_prop : Measurable fun w : P2 => w.snd).prodMk
            ((by fun_prop : Measurable fun w : P2 => w.fst).sub
              (((hreg_T n t).1).comp (by fun_prop : Measurable fun w : P2 => w.fst))))
      rw [hCn_phase n t]
      change ∫ w : P2, ⟪w.snd, w.fst - T_opt_n n t w.fst⟫ ∂((ν_n n t : Measure P).map (WithLp.toLp 2)) = _
      rw [integral_map hm_toLp.aemeasurable hm_in.aestronglyMeasurable]
      rfl
    have hint_lim :
        (∫ w : P2, ⟪w.snd, w.fst - T_opt t w.fst⟫ ∂(ν_lp t : Measure P2)) = C t := by
      have hm_toLp : Measurable (WithLp.toLp 2 : P → P2) := toLp_cm.continuous.measurable
      have hm_in : Measurable (fun w : P2 => ⟪w.snd, w.fst - T_opt t w.fst⟫) :=
        continuous_inner.measurable.comp
          ((by fun_prop : Measurable fun w : P2 => w.snd).prodMk
            ((by fun_prop : Measurable fun w : P2 => w.fst).sub
              ((hT_meas t).comp (by fun_prop : Measurable fun w : P2 => w.fst))))
      change ∫ w : P2, ⟪w.snd, w.fst - T_opt t w.fst⟫ ∂((ν t : Measure P).map (WithLp.toLp 2)) = _
      rw [integral_map hm_toLp.aemeasurable hm_in.aestronglyMeasurable]
      rfl
    exact hfin.congr' (Eventually.of_forall hint_n) |>.trans (by rw [hint_lim])
  have hCn_unif_bd : ∃ M_C : ℝ, ∀ (n : ℕ) (t : Icc 0 T), ‖C_n n t‖ ≤ M_C := by
    have hσ_sq : Integrable (fun y : V => ‖y‖ ^ 2) (σ : Measure V) := by
      refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
      change (∫⁻ y : V, ‖‖y‖ ^ 2‖ₑ ∂(σ : Measure V)) < ⊤
      refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hσ2
      rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm, ← ENNReal.rpow_two]
    let M_σ2 : ℝ := ∫ y : V, ‖y‖ ^ 2 ∂(σ : Measure V)
    refine ⟨M_2 + M_σ2, fun n t => ?_⟩
    rw [hCn_phase n t]
    have hmom_νn : Integrable (fun z : P => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) (ν_n n t : Measure P) := by
      have hm_toLp : Measurable (WithLp.toLp 2 : P → P2) := toLp_cm.continuous.measurable
      have h0 : Integrable (fun w : P2 => ‖w‖ ^ 2) (ν_n_lp n t : Measure P2) := by
        refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
        change (∫⁻ w : P2, ‖‖w‖ ^ 2‖ₑ ∂(ν_n_lp n t : Measure P2)) < ⊤
        refine lt_of_le_of_lt (lintegral_mono fun w => ?_) (hνn2 n t)
        rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm, ← ENNReal.rpow_two]
      have hnorm_am : AEStronglyMeasurable (fun w : P2 => ‖w‖ ^ 2) ((ν_n n t : Measure P).map (WithLp.toLp 2)) :=
        (continuous_norm.pow 2).aestronglyMeasurable
      change Integrable (fun w : P2 => ‖w‖ ^ 2) ((ν_n n t : Measure P).map (WithLp.toLp 2)) at h0
      rw [integrable_map_measure hnorm_am hm_toLp.aemeasurable] at h0
      exact h0.congr (Eventually.of_forall fun z => WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 z))
    have hsp_n_eq : (ν_n n t : Measure P).map Prod.fst = (μ_sp_n n t : Measure V) := by
      have h1 := congrArg (fun η : ProbabilityMeasure V => (η : Measure V)) (hνn_map_fst n t)
      have hf1 : Measurable (fun z : P2 => z.fst) := (WithLp.continuous_fst 2 V V).measurable
      have hf2 : Measurable (toLp_cm : P → P2) := toLp_cm.continuous.measurable
      change (((ν_n n t).map toLp_cm : ProbabilityMeasure P2).map (fun z : P2 => z.fst) : Measure V) = _ at h1
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map hf1 hf2] at h1
      exact h1
    have hT2_νn : Integrable (fun z : P => ‖T_opt_n n t z.1‖ ^ 2) (ν_n n t : Measure P) := by
      have hT_m := (hreg_T n t).1
      have hT_p := (hreg_T n t).2.1
      have hT2_sp : Integrable (fun x : V => ‖T_opt_n n t x‖ ^ 2) (μ_sp_n n t : Measure V) :=
        (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable hT_m.aemeasurable).mp
          (by rwa [hT_p])
      rw [← hsp_n_eq, integrable_map_measure (hT_m.norm.pow_const 2).aestronglyMeasurable
        measurable_fst.aemeasurable] at hT2_sp
      exact hT2_sp
    have h_dom : Integrable (fun z : P => (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) + ‖T_opt_n n t z.1‖ ^ 2)
        (ν_n n t : Measure P) := hmom_νn.add hT2_νn
    have h_in_int : Integrable (fun z : P => ‖⟪z.2, z.1 - T_opt_n n t z.1⟫‖) (ν_n n t : Measure P) :=
      (h_dom.mono' ((continuous_inner.measurable.comp
        (measurable_snd.prodMk (measurable_fst.sub ((hreg_T n t).1.comp measurable_fst)))).norm.aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_norm]
          exact abs_real_inner_sub_le z.2 z.1 (T_opt_n n t z.1)))
    have h_abs := abs_integral_le_integral_abs (f := fun z : P => ⟪z.2, z.1 - T_opt_n n t z.1⟫)
      (μ := (ν_n n t : Measure P))
    have h_mono : (∫ z : P, |⟪z.2, z.1 - T_opt_n n t z.1⟫| ∂(ν_n n t : Measure P)) ≤
        ∫ z : P, ((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) + ‖T_opt_n n t z.1‖ ^ 2) ∂(ν_n n t : Measure P) := by
      refine integral_mono (h_in_int.congr (Eventually.of_forall fun _ => Real.norm_eq_abs _)) h_dom fun z => ?_
      exact abs_real_inner_sub_le z.2 z.1 (T_opt_n n t z.1)
    have h_T2_eq : (∫ z : P, ‖T_opt_n n t z.1‖ ^ 2 ∂(ν_n n t : Measure P)) = M_σ2 := by
      have h1 : (∫ z : P, ‖T_opt_n n t z.1‖ ^ 2 ∂(ν_n n t : Measure P)) =
          ∫ x : V, ‖T_opt_n n t x‖ ^ 2 ∂(μ_sp_n n t : Measure V) := by
        rw [← hsp_n_eq, integral_map measurable_fst.aemeasurable
          ((hreg_T n t).1.norm.pow_const 2).aestronglyMeasurable]
      have hnorm_am : AEStronglyMeasurable (fun y : V => ‖y‖ ^ 2) ((μ_sp_n n t : Measure V).map (T_opt_n n t)) :=
        (continuous_norm.pow 2).aestronglyMeasurable
      dsimp only [M_σ2]
      rw [h1, ← (hreg_T n t).2.1, integral_map (hreg_T n t).1.aemeasurable hnorm_am]
    rw [Real.norm_eq_abs]
    refine h_abs.trans (h_mono.trans ?_)
    rw [integral_add hmom_νn hT2_νn, h_T2_eq]
    exact add_le_add_left (hmom_n_bd n t) M_σ2
  have hDn_tend : ∀ t : Icc 0 T, Tendsto (fun n => D_n n t) atTop (𝓝 (D t)) := by
    intro t
    have hw2_fst : Tendsto (fun n => wasserstein 2 (μ_sp_n n t) (μ_spatial t)) atTop (𝓝 0) := by
      have hw2_t : Tendsto (fun n => wasserstein 2 (ν_n_lp n t) (ν_lp t)) atTop (𝓝 0) := by
        have hle : ∀ n : ℕ, wasserstein 2 (ν_n_lp n t) (ν_lp t) ≤
            ⨆ s : Icc 0 T, wasserstein 2 (ν_n_lp n s) (ν_lp s) :=
          fun n => le_iSup (fun s : Icc 0 T => wasserstein 2 (ν_n_lp n s) (ν_lp s)) t
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw2_unif (fun _ => bot_le) hle
      have h_le : ∀ n : ℕ, wasserstein 2 (μ_sp_n n t) (μ_spatial t) ≤ wasserstein 2 (ν_n_lp n t) (ν_lp t) := by
        intro n
        rw [← hνn_map_fst n t, ← hν_map_fst t]
        have hlip : LipschitzWith 1 (fun z : P2 => z.fst) :=
          LipschitzWith.of_dist_le_mul fun x y => by
            rw [NNReal.coe_one, one_mul, dist_eq_norm]
            have hsq : ‖(x - y).fst‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
              rw [WithLp.prod_norm_sq_eq_of_L2 (x - y)]
              exact le_add_of_nonneg_right (sq_nonneg _)
            exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
        exact (wasserstein_two_map_le hlip (ν_n_lp n t) (ν_lp t)).trans_eq (by simp)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw2_t (fun _ => bot_le) h_le
    -- Triangle inequality gives `W₂(μ_sp_n n t, σ) → W₂(μ_spatial t, σ)`
    have hw_diff : ∀ n : ℕ, |((wasserstein 2 (μ_sp_n n t) σ).toReal) - (wasserstein 2 (μ_spatial t) σ).toReal| ≤
        (wasserstein 2 (μ_sp_n n t) (μ_spatial t)).toReal := by
      intro n
      have htri1 := wasserstein_triangle (by norm_num : (1 : ℝ) ≤ 2) (μ_sp_n n t) (μ_spatial t) σ
      have htri2 := wasserstein_triangle (by norm_num : (1 : ℝ) ≤ 2) (μ_spatial t) (μ_sp_n n t) σ
      rw [wasserstein_comm (p := 2) (μ_spatial t) (μ_sp_n n t)] at htri2
      have hf1 : wasserstein 2 (μ_spatial t) σ ≠ ⊤ := by
        have hcost_lt : transportCost 2 (μ_spatial t) σ < ⊤ := by
          change transportCost 2 ((ν t).map Prod.fst) σ < ⊤
          rw [← hT_opt t]
          have hx2 : Integrable (fun x : V => ‖x‖ ^ 2) (μ_spatial t : Measure V) := by
            have h0 : Integrable (fun w : P2 => ‖w‖ ^ 2) (ν_lp t : Measure P2) := by
              refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
              change (∫⁻ w : P2, ‖‖w‖ ^ 2‖ₑ ∂(ν_lp t : Measure P2)) < ⊤
              refine lt_of_le_of_lt (lintegral_mono fun w => ?_) (hν2 t)
              rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
                ofReal_norm, ← ENNReal.rpow_two]
            have hsp_t := congrArg (fun η : ProbabilityMeasure V => (η : Measure V)) (hν_map_fst t)
            rw [← hsp_t, ProbabilityMeasure.toMeasure_map, integrable_map_measure
              (by fun_prop : AEStronglyMeasurable (fun x : V => ‖x‖ ^ 2) _)
              (WithLp.continuous_fst 2 V V).measurable.aemeasurable]
            refine h0.mono' ((continuous_norm.pow 2).comp (WithLp.continuous_fst 2 V V)).aestronglyMeasurable
              (Eventually.of_forall fun w => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), WithLp.prod_norm_sq_eq_of_L2 w]
            dsimp only [Function.comp_def]
            linarith [sq_nonneg ‖w.snd‖]
          have hT2 : Integrable (fun x : V => ‖T_opt t x‖ ^ 2) (μ_spatial t : Measure V) := by
            have hσ_sq : Integrable (fun y : V => ‖y‖ ^ 2) (σ : Measure V) := by
              refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
              change (∫⁻ y : V, ‖‖y‖ ^ 2‖ₑ ∂(σ : Measure V)) < ⊤
              refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hσ2
              rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
                ofReal_norm, ← ENNReal.rpow_two]
            have hμ_t_eq : (μ_spatial t : Measure V) = ((ν t).map Prod.fst : Measure V) := rfl
            exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : V => ‖x‖ ^ 2) _)
              (hT_meas t).aemeasurable).mp (by rw [hμ_t_eq, hT_push t]; exact hσ_sq)
          have hdiff_int : Integrable (fun x : V => ‖x - T_opt t x‖ ^ 2) (μ_spatial t : Measure V) :=
            ((hx2.add hT2).const_mul 2).mono' ((continuous_id.measurable.sub (hT_meas t)).norm.pow_const 2).aestronglyMeasurable
              (Eventually.of_forall fun x => by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                exact norm_sub_sq_le x (T_opt t x))
          refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hdiff_int.hasFiniteIntegral
          rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
            Real.eNorm_of_nonneg (sq_nonneg _)]
        rw [wasserstein]
        exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hcost_lt.ne |>.ne
      have hf2 : wasserstein 2 (μ_sp_n n t) (μ_spatial t) ≠ ⊤ := by
        have hcost_lt : transportCost 2 (μ_sp_n n t) (μ_spatial t) < ⊤ := by
          have h1 := hreg_mom2 n t
          have h2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) < ⊤ := by
            have hsp_t := congrArg (fun η : ProbabilityMeasure V => (η : Measure V)) (hν_map_fst t)
            rw [← hsp_t, ProbabilityMeasure.toMeasure_map, lintegral_map (by fun_prop)
              (WithLp.continuous_fst 2 V V).measurable]
            refine lt_of_le_of_lt (lintegral_mono fun w => ?_) (hν2 t)
            rw [eNorm_two_withLp_prod w]
            exact le_self_add
          let π_tr : ProbabilityMeasure (V × V) := (μ_sp_n n t).prod (μ_spatial t)
          have h_cpl : IsCoupling (μ_sp_n n t) (μ_spatial t) π_tr :=
            ⟨(Measure.fst_prod).symm, (Measure.snd_prod).symm⟩
          refine lt_of_le_of_lt (transportCost_le_of_isCoupling (p := 2) h_cpl) ?_
          change ∫⁻ q : V × V, edist q.1 q.2 ^ (2 : ℝ) ∂((μ_sp_n n t : Measure V).prod (μ_spatial t : Measure V)) < ⊤
          refine lt_of_le_of_lt
            (lintegral_mono (g := fun q : V × V => 2 * (‖q.1‖ₑ ^ (2 : ℝ) + ‖q.2‖ₑ ^ (2 : ℝ))) fun q => ?_) ?_
          · have h_ed : edist q.1 q.2 ^ (2 : ℝ) ≤ 2 * (‖q.1‖ₑ ^ (2 : ℝ) + ‖q.2‖ₑ ^ (2 : ℝ)) := by
              have h0 : edist q.1 q.2 ≤ ‖q.1‖ₑ + ‖q.2‖ₑ := by
                calc edist q.1 q.2 ≤ edist q.1 0 + edist 0 q.2 := edist_triangle _ 0 _
                  _ = ‖q.1‖ₑ + ‖q.2‖ₑ := by rw [edist_zero_right, edist_zero_left]; rfl
              refine (ENNReal.rpow_le_rpow h0 (by positivity)).trans ?_
              calc (‖q.1‖ₑ + ‖q.2‖ₑ) ^ (2 : ℝ)
                  = ENNReal.ofReal ((‖q.1‖ + ‖q.2‖) ^ 2) := by
                      rw [← ofReal_norm, ← ofReal_norm,
                        ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
                        ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)]
                _ ≤ ENNReal.ofReal (2 * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) :=
                      ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖q.1‖ - ‖q.2‖)])
                _ = 2 * (‖q.1‖ₑ ^ (2 : ℝ) + ‖q.2‖ₑ ^ (2 : ℝ)) := by
                      rw [ENNReal.ofReal_mul zero_le_two,
                        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
                        ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
                        ofReal_norm, ofReal_norm, ← ENNReal.rpow_two, ← ENNReal.rpow_two,
                        ENNReal.ofReal_ofNat]
            exact h_ed
          · have hm_en2 : Measurable (fun x : V => ‖x‖ₑ ^ (2 : ℝ)) :=
              continuous_eNorm.measurable.pow_const 2
            have hm_pair : Measurable (fun q : V × V => ‖q.1‖ₑ ^ (2 : ℝ) + ‖q.2‖ₑ ^ (2 : ℝ)) :=
              (hm_en2.comp measurable_fst).add (hm_en2.comp measurable_snd)
            rw [lintegral_const_mul _ hm_pair, lintegral_prod _ hm_pair.aemeasurable]
            have hadd : (∫⁻ x : V, ∫⁻ y : V, ‖x‖ₑ ^ (2 : ℝ) + ‖y‖ₑ ^ (2 : ℝ) ∂(μ_spatial t : Measure V)
                ∂(μ_sp_n n t : Measure V)) =
                (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_sp_n n t : Measure V)) +
                  (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) := by
              have : IsProbabilityMeasure (μ_spatial t : Measure V) := (μ_spatial t).prop
              have : IsProbabilityMeasure (μ_sp_n n t : Measure V) := (μ_sp_n n t).prop
              simp_rw [lintegral_add_right _ hm_en2, lintegral_const, measure_univ, mul_one]
              rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
            rw [hadd]
            exact ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)
        rw [wasserstein]
        exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hcost_lt.ne |>.ne
      have hf3 : wasserstein 2 (μ_sp_n n t) σ ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf2, hf1⟩) htri1
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf2, hf1⟩) htri1
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf2, hf3⟩) htri2
      rw [ENNReal.toReal_add hf2 hf1] at h1
      rw [ENNReal.toReal_add hf2 hf3] at h2
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hw_toReal_tend : Tendsto (fun n => (wasserstein 2 (μ_sp_n n t) σ).toReal) atTop
        (𝓝 (wasserstein 2 (μ_spatial t) σ).toReal) := by
      have h0 : Tendsto (fun n => (wasserstein 2 (μ_sp_n n t) (μ_spatial t)).toReal) atTop (𝓝 0) := by
        simpa [ENNReal.toReal_zero, Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hw2_fst
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => norm_nonneg _)
        (fun n => by simpa [Real.norm_eq_abs] using hw_diff n)
    have hsq_tend : Tendsto (fun n => (1 / 2 : ℝ) * (wasserstein 2 (μ_sp_n n t) σ).toReal ^ 2) atTop
        (𝓝 ((1 / 2 : ℝ) * (wasserstein 2 (μ_spatial t) σ).toReal ^ 2)) :=
      tendsto_const_nhds.mul (hw_toReal_tend.pow 2)
    have hD_rew : ∀ {η : ProbabilityMeasure V},
        (1 / 2 : ℝ) * (transportCost 2 η σ).toReal = (1 / 2 : ℝ) * (wasserstein 2 η σ).toReal ^ 2 := by
      intro η
      have heq : transportCost 2 η σ = wasserstein 2 η σ ^ (2 : ℝ) := by
        rw [wasserstein, ← ENNReal.rpow_mul]; norm_num
      rw [heq, ENNReal.rpow_two, ENNReal.toReal_pow]
    simpa only [D_n, D, hD_rew] using hsq_tend
  -- Continuity of `D`, FTC `D t - D s = ∫ r in s.1..t.1, C_ext r`, and `HasDerivAt D_ext (C_ext t) t`
  have hD_ftc : ∀ s t : Icc 0 T, D t - D s = ∫ r in s.1..t.1, C_ext r := by
    intro s t
    have hint_lim : Tendsto (fun n => ∫ r in s.1..t.1, C_n_ext n r) atTop (𝓝 (∫ r in s.1..t.1, C_ext r)) := by
      obtain ⟨M_C, hM_C⟩ := hCn_unif_bd
      by_cases hst : s.1 ≤ t.1
      · simp_rw [intervalIntegral.integral_of_le hst]
        refine tendsto_integral_of_dominated_convergence (fun _ => max M_C 0)
          (fun n => ((hreg_Cc n).comp continuous_projIcc).aestronglyMeasurable)
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          (fun n => ae_restrict_of_forall_mem measurableSet_Ioc fun r _ =>
            (hM_C n (projIcc 0 T hT.le r)).trans (le_max_left _ _))
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ => hCn_tend (projIcc 0 T hT.le r))
      · have hts : t.1 ≤ s.1 := le_of_not_ge hst
        simp_rw [intervalIntegral.integral_symm t.1 s.1, intervalIntegral.integral_of_le hts]
        refine Tendsto.neg ?_
        refine tendsto_integral_of_dominated_convergence (fun _ => max M_C 0)
          (fun n => ((hreg_Cc n).comp continuous_projIcc).aestronglyMeasurable)
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          (fun n => ae_restrict_of_forall_mem measurableSet_Ioc fun r _ =>
            (hM_C n (projIcc 0 T hT.le r)).trans (le_max_left _ _))
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ => hCn_tend (projIcc 0 T hT.le r))
    have h_eq_n : ∀ n : ℕ, D_n n t - D_n n s = ∫ r in s.1..t.1, C_n_ext n r :=
      fun n => hreg_D_ftc n s t
    have hlhs : Tendsto (fun n => D_n n t - D_n n s) atTop (𝓝 (D t - D s)) :=
      (hDn_tend t).sub (hDn_tend s)
    exact tendsto_nhds_unique (hlhs.congr fun n => h_eq_n n) hint_lim
  have hD_cont : Continuous D := by
    rw [continuous_iff_continuousAt]
    intro t
    have hint_cont : Continuous (fun s : Icc 0 T => D t + ∫ r in t.1..s.1, C_ext r) := by
      have hc : Continuous (fun r : ℝ => C_ext r) := hC_cont.comp continuous_projIcc
      have hi : IntervalIntegrable C_ext volume t.1 t.1 := hc.intervalIntegrable _ _
      exact continuous_const.add
        ((intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) t.1).comp
          continuous_subtype_val)
    have heq : D = fun s : Icc 0 T => D t + ∫ r in t.1..s.1, C_ext r := funext fun s => by
      linarith [hD_ftc t s]
    rw [heq]
    exact hint_cont.continuousAt
  have hD_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt D_ext (C_ext t) t := by
    intro t ht
    have hC_ext_cont : Continuous C_ext := hC_cont.comp continuous_projIcc
    let F_prim : ℝ → ℝ := fun s => D ⟨0, ⟨le_rfl, hT.le⟩⟩ + ∫ r in (0 : ℝ)..s, C_ext r
    have hF_deriv : HasDerivAt F_prim (C_ext t) t := by
      have h0 := intervalIntegral.integral_hasDerivAt_right
        (hC_ext_cont.intervalIntegrable 0 t)
        (hC_ext_cont.stronglyMeasurableAtFilter _ _) hC_ext_cont.continuousAt
      simpa [F_prim] using h0.const_add (D ⟨0, ⟨le_rfl, hT.le⟩⟩)
    have hev : D_ext =ᶠ[𝓝 t] F_prim := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hproj : projIcc 0 T hT.le s = ⟨s, Ioo_subset_Icc_self hs⟩ :=
        projIcc_of_mem hT.le (Ioo_subset_Icc_self hs)
      dsimp [D_ext, F_prim]
      rw [hproj]
      linarith [hD_ftc ⟨0, ⟨le_rfl, hT.le⟩⟩ ⟨s, Ioo_subset_Icc_self hs⟩]
    exact hF_deriv.congr_of_eventuallyEq hev
  -- Now apply `transport_stability.2` for `Ctrl` convergence and integrability
  let ρs_lp : ℕ → ℝ × P2 → ℝ := fun n q => ρ_n n (q.1, q.2.ofLp)
  let ρ_lp : ℝ × P2 → ℝ := fun q => ρ (q.1, q.2.ofLp)
  have hlaws_lp : ∀ n (t : Icc 0 T), (ν_n_lp n t : Measure P2) =
      volume.withDensity (fun w => ENNReal.ofReal (ρs_lp n (t.1, w))) := by
    intro n t
    have hρn_m : Measurable (fun z : P => ρ_n n (t.1, z)) :=
      ((continuous_const.mul hw_cd.continuous).add
        (continuous_const.mul (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)))).measurable
    change ((ν_n n t : Measure P).map (WithLp.toLp 2)) = _
    rw [hν_n_eq n t]
    exact map_toLp_withDensity_eq (fun z : P => ρ_n n (t.1, z)) hρn_m
  have hlaw_lp : ∀ t : Icc 0 T, (ν_lp t : Measure P2) =
      volume.withDensity (fun w => ENNReal.ofReal (ρ_lp (t.1, w))) := by
    intro t
    have hρ_m : Measurable (fun z : P => ρ (t.1, z)) :=
      (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    change ((ν t : Measure P).map (WithLp.toLp 2)) = _
    rw [hν t]
    exact map_toLp_withDensity_eq (fun z : P => ρ (t.1, z)) hρ_m
  have hν_lp_w2c : ∀ t : Icc 0 T, Tendsto (fun s => wasserstein 2 (ν_lp s) (ν_lp t)) (𝓝 t) (𝓝 0) :=
    hν_w2c
  have hνn_lp_w2c : ∀ n (t : Icc 0 T), Tendsto (fun s => wasserstein 2 (ν_n_lp n s) (ν_n_lp n t)) (𝓝 t) (𝓝 0) :=
    hνn_w2c
  obtain ⟨Hs, H, hHs_sm, hH_sm, hHs_opt, hH_opt, hHs_mem, hH_mem, hdisp_tend, _⟩ :=
    (SpaceTimeHWI.Paper.transport_stability σ hσ2).2 T hT.le ν_n_lp ν_lp hνn2 hν2
      hνn_lp_w2c hν_lp_w2c hw2_unif hρ_n_tp_int hρ_tp_int
      (fun n _ => Eventually.of_forall fun _ => by
        dsimp [ρs_lp, ρ_n, δ_n]
        have h1 : 0 ≤ ((n : ℝ) + 2)⁻¹ := by positivity
        have h2 : 0 ≤ 1 - ((n : ℝ) + 2)⁻¹ :=
          sub_nonneg.mpr (by rw [inv_le_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n])
        exact add_nonneg (mul_nonneg h1 (hw_pos _).le) (mul_nonneg h2 (hρ_nn _)))
      (fun _ => Eventually.of_forall fun _ => hρ_nn _)
      hlaws_lp hlaw_lp hρ_toL1
  -- Identify `T_opt_n n t` with `Hs n (t, ·)` everywhere (since `ρ_n > 0`) and `T_opt t` with `H (t, ·)` a.e.
  have hT_n_ae : ∀ n (t : Icc 0 T), T_opt_n n t =ᵐ[volume] fun x : V => Hs n (t, x) := by
    intro n t
    have hsp_eq : μ_sp_n n t = (ν_n_lp n t).map (fun z : P2 => z.fst) := (hνn_map_fst n t).symm
    have hH_m : Measurable (fun x : V => Hs n (t, x)) :=
      (hHs_sm n).measurable.comp (measurable_const.prodMk measurable_id)
    have hT_n_m := (hreg_T n t).1
    have hT_n_p := (hreg_T n t).2.1
    have hT_n_o := (hreg_T n t).2.2
    obtain ⟨U₀, _, hU₀_p, hU₀_o, huniq⟩ := exists_optimal_map_ae_unique (μ_sp_n n t) σ
      (hreg_mom2 n t) hσ2 (by rw [hsp_eq]; exact hνn_lp_ac n t)
    have h1 := huniq (T_opt_n n t) hT_n_m hT_n_p hT_n_o
    have h2 := huniq (fun x => Hs n (t, x)) hH_m
      (by rw [hsp_eq]; exact (hHs_opt n t).1) (by rw [hsp_eq]; exact (hHs_opt n t).2)
    have h_ae_sp : T_opt_n n t =ᵐ[(μ_sp_n n t : Measure V)] fun x => Hs n (t, x) := h1.trans h2.symm
    exact (hreg_vol_ac n t).ae_le h_ae_sp
  have hT_ae : ∀ t : Icc 0 T, T_opt t =ᵐ[(μ_spatial t : Measure V)] fun x : V => H (t, x) := by
    intro t
    have hH_m : Measurable (fun x : V => H (t, x)) :=
      hH_sm.measurable.comp (measurable_const.prodMk measurable_id)
    have hsp_eq : μ_spatial t = (ν_lp t).map (fun z : P2 => z.fst) := (hν_map_fst t).symm
    have hμ_sp2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) < ⊤ := by
      rw [hsp_eq, ProbabilityMeasure.toMeasure_map,
        lintegral_map (by fun_prop) (WithLp.continuous_fst 2 V V).measurable]
      refine lt_of_le_of_lt (lintegral_mono fun w => ?_) (hν2 t)
      rw [eNorm_two_withLp_prod w]
      exact le_self_add
    obtain ⟨_, _, _, _, huniq⟩ := exists_optimal_map_ae_unique (μ_spatial t) σ hμ_sp2 hσ2
      (by rw [hsp_eq]; exact hν_lp_ac t)
    have h1 := huniq (T_opt t) (hT_meas t) (hT_push t) (hT_opt t)
    have h2 := huniq (fun x => H (t, x)) hH_m
      (by rw [hsp_eq]; exact (hH_opt t).1) (by rw [hsp_eq]; exact (hH_opt t).2)
    exact h1.trans h2.symm
  -- Build `L¹(Ioo 0 T)` convergence of `Ctrl_n_ext n` to `Ctrl_tilde_ext` and `IntegrableOn Ctrl_ext (Ioo 0 T)`
  have hsp_meas_eq : ∀ t : Icc 0 T, (μ_spatial t : Measure V) = (ν t : Measure P).map Prod.fst := fun t => by
    change ((ν t).map Prod.fst : Measure V) = _
    rw [ProbabilityMeasure.toMeasure_map]
  let Ctrl_tilde : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪F_tilde (t.1, z), z.1 - T_opt t z.1⟫
  let Ctrl_tilde_ext : ℝ → ℝ := fun t => Ctrl_tilde (projIcc 0 T hT.le t)
  have hCtrl_tilde_integrable : IntegrableOn Ctrl_tilde_ext (Ioo 0 T) volume ∧
      (∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T → (∀ t, 0 ≤ η t) →
        Tendsto (fun n => ∫ t in Ioo 0 T, Ctrl_n_ext n t * η t) atTop
          (𝓝 (∫ t in Ioo 0 T, Ctrl_tilde_ext t * η t))) :=
    compact_comparison_ctrl_tilde_limit hT hU hρ_cd hρ_nn hF_cd hsupp haction ν hν μ_spatial
      hsp_meas_eq T_opt hT_meas T_opt_n Hs H hHs_sm hH_sm hT_n_ae hT_ae
      hG_lp hG_n_lp hG_tendsto hHs_mem hH_mem hdisp_tend Ctrl_n hreg_Ctrl_c hCtrln_phase
  have hCtrl_int : IntegrableOn Ctrl_ext (Ioo 0 T) volume :=
    compact_comparison_ctrl_integrable hT hU hρ_cd hρ_nn hF_cd hsupp haction hσ2 ν hν μ_spatial
      hsp_meas_eq T_opt hT_meas hT_push H hH_sm hT_ae hH_mem hCtrl_tilde_integrable.1
  -- Assemble all conclusions!
  refine ⟨hD_cont, hC_cont, hD_deriv, hD_ftc,
    fun t => ⟨(hkl_all t).1, (hkl_all t).2.1⟩,
    hH_tot_cont, hH_x_cont, hH_v_cont, hCtrl_int,
    fun η hη_cd hη_supp hη_sub hη_nn => ?_⟩
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  -- Pass `n → ∞` in the distributional inequalities of `RegularComparison`, then shift reference
  have hD_n_bd : ∀ n (t : Icc 0 T), ‖D_n n t‖ ≤ M_2 + ∫ y : V, ‖y‖ ^ 2 ∂(σ : Measure V) := by
    intro n t
    have h_cost_le : (transportCost 2 (μ_sp_n n t) σ).toReal ≤ 2 * (M_2 + ∫ y : V, ‖y‖ ^ 2 ∂(σ : Measure V)) := by
      have hσ_sq : Integrable (fun y : V => ‖y‖ ^ 2) (σ : Measure V) := by
        refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
        change (∫⁻ y : V, ‖‖y‖ ^ 2‖ₑ ∂(σ : Measure V)) < ⊤
        refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hσ2
        rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm, ← ENNReal.rpow_two]
      have hμ_sq : Integrable (fun x : V => ‖x‖ ^ 2) (μ_sp_n n t : Measure V) := by
        refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
        change (∫⁻ x : V, ‖‖x‖ ^ 2‖ₑ ∂(μ_sp_n n t : Measure V)) < ⊤
        refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (hreg_mom2 n t)
        rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm, ← ENNReal.rpow_two]
      have hT_o := hreg_T n t
      have hT2_sp : Integrable (fun x : V => ‖T_opt_n n t x‖ ^ 2) (μ_sp_n n t : Measure V) :=
        (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable hT_o.1.aemeasurable).mp
          (by rwa [hT_o.2.1])
      have hsum_sp : Integrable (fun x : V => ‖x‖ ^ 2 + ‖T_opt_n n t x‖ ^ 2) (μ_sp_n n t : Measure V) :=
        hμ_sq.add hT2_sp
      have h_diff_int : Integrable (fun x : V => ‖x - T_opt_n n t x‖ ^ 2) (μ_sp_n n t : Measure V) :=
        (hsum_sp.const_mul 2).mono'
          ((continuous_id.measurable.sub hT_o.1).norm.pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact norm_sub_sq_le x (T_opt_n n t x))
      rw [← hT_o.2.2]
      have hlin_eq : (∫⁻ x : V, edist x (T_opt_n n t x) ^ (2 : ℝ) ∂(μ_sp_n n t : Measure V)) =
          ENNReal.ofReal (∫ x : V, ‖x - T_opt_n n t x‖ ^ 2 ∂(μ_sp_n n t : Measure V)) := by
        rw [ofReal_integral_eq_lintegral_ofReal h_diff_int (Eventually.of_forall fun _ => sq_nonneg _)]
        refine lintegral_congr fun x => ?_
        rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hlin_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
      have h_le := integral_mono h_diff_int (hsum_sp.const_mul 2) fun x =>
        norm_sub_sq_le x (T_opt_n n t x)
      have hT2_eq : (∫ x : V, ‖T_opt_n n t x‖ ^ 2 ∂(μ_sp_n n t : Measure V)) =
          ∫ y : V, ‖y‖ ^ 2 ∂(σ : Measure V) := by
        have hnorm_am : AEStronglyMeasurable (fun y : V => ‖y‖ ^ 2) ((μ_sp_n n t : Measure V).map (T_opt_n n t)) :=
          (continuous_norm.pow 2).aestronglyMeasurable
        rw [← hT_o.2.1, integral_map hT_o.1.aemeasurable hnorm_am]
      rw [integral_const_mul, integral_add hμ_sq hT2_sp, hT2_eq] at h_le
      have h_x_le : (∫ x : V, ‖x‖ ^ 2 ∂(μ_sp_n n t : Measure V)) ≤ M_2 := by
        have hsp_eq : (ν_n n t : Measure P).map Prod.fst = (μ_sp_n n t : Measure V) := by
          have h1 := congrArg (fun η : ProbabilityMeasure V => (η : Measure V)) (hνn_map_fst n t)
          have hf1 : Measurable (fun z : P2 => z.fst) := (WithLp.continuous_fst 2 V V).measurable
          have hf2 : Measurable (toLp_cm : P → P2) := toLp_cm.continuous.measurable
          change (((ν_n n t).map toLp_cm : ProbabilityMeasure P2).map (fun z : P2 => z.fst) : Measure V) = _ at h1
          rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
            Measure.map_map hf1 hf2] at h1
          exact h1
        have h1 : (∫ x : V, ‖x‖ ^ 2 ∂(μ_sp_n n t : Measure V)) =
            ∫ z : P, ‖z.1‖ ^ 2 ∂(ν_n n t : Measure P) := by
          rw [← hsp_eq, integral_map measurable_fst.aemeasurable
            (by fun_prop : AEStronglyMeasurable (fun x : V => ‖x‖ ^ 2) _)]
        have hmom_νn : Integrable (fun z : P => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) (ν_n n t : Measure P) := by
          have hm_toLp : Measurable (WithLp.toLp 2 : P → P2) := toLp_cm.continuous.measurable
          have h0 : Integrable (fun w : P2 => ‖w‖ ^ 2) (ν_n_lp n t : Measure P2) := by
            refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
            change (∫⁻ w : P2, ‖‖w‖ ^ 2‖ₑ ∂(ν_n_lp n t : Measure P2)) < ⊤
            refine lt_of_le_of_lt (lintegral_mono fun w => ?_) (hνn2 n t)
            rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
              ofReal_norm, ← ENNReal.rpow_two]
          have hnorm_am : AEStronglyMeasurable (fun w : P2 => ‖w‖ ^ 2) ((ν_n n t : Measure P).map (WithLp.toLp 2)) :=
            (continuous_norm.pow 2).aestronglyMeasurable
          change Integrable (fun w : P2 => ‖w‖ ^ 2) ((ν_n n t : Measure P).map (WithLp.toLp 2)) at h0
          rw [integrable_map_measure hnorm_am hm_toLp.aemeasurable] at h0
          exact h0.congr (Eventually.of_forall fun z => WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 z))
        have hx_νn : Integrable (fun z : P => ‖z.1‖ ^ 2) (ν_n n t : Measure P) :=
          hmom_νn.mono' ((continuous_norm.pow 2).comp continuous_fst).aestronglyMeasurable
            (Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact le_add_of_nonneg_right (sq_nonneg _))
        rw [h1]
        exact (integral_mono hx_νn hmom_νn (fun z => le_add_of_nonneg_right (sq_nonneg _))).trans
          (hmom_n_bd n t)
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg)]
    linarith
  have h_n_lim_D2 : Tendsto (fun n => ∫ t in Ioo 0 T, D_n_ext n t * deriv (deriv η) t) atTop
      (𝓝 (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t)) := by
    have hη2_cont : Continuous (fun t => deriv (deriv η) t) := by
      have h1 : ContDiff ℝ 1 (deriv η) := (contDiff_succ_iff_deriv (n := 1)).mp hη_cd |>.2.2
      exact (contDiff_succ_iff_deriv (n := 0)).mp h1 |>.2.2.continuous
    obtain ⟨M_d2, hM_d2⟩ := isCompact_Icc.bddAbove_image hη2_cont.norm.continuousOn
    refine tendsto_integral_of_dominated_convergence
      (fun _ => (M_2 + ∫ y : V, ‖y‖ ^ 2 ∂(σ : Measure V)) * max M_d2 0)
      (fun n => (((hreg_Dc n).comp continuous_projIcc).mul hη2_cont).aestronglyMeasurable)
      (integrable_const _)
      (fun n => ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => by
        rw [norm_mul]
        exact mul_le_mul (hD_n_bd n _) ((hM_d2 ⟨t, Ioo_subset_Icc_self ht, rfl⟩).trans (le_max_left _ _))
          (norm_nonneg _) (by positivity))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t _ =>
        (hDn_tend (projIcc 0 T hT.le t)).mul_const _)
  have h_n_lim_C1 : Tendsto (fun n => -(∫ t in Ioo 0 T, C_n_ext n t * deriv η t)) atTop
      (𝓝 (-(∫ t in Ioo 0 T, C_ext t * deriv η t))) := by
    obtain ⟨M_C, hM_C⟩ := hCn_unif_bd
    have hη1_cont : Continuous (deriv η) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hη_cd).2.2.continuous
    obtain ⟨M_d1, hM_d1⟩ := isCompact_Icc.bddAbove_image hη1_cont.norm.continuousOn
    refine Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence
      (fun _ => max M_C 0 * max M_d1 0)
      (fun n => (((hreg_Cc n).comp continuous_projIcc).mul hη1_cont).aestronglyMeasurable)
      (integrable_const _)
      (fun n => ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => by
        rw [norm_mul]
        exact mul_le_mul ((hM_C n _).trans (le_max_left _ _))
          ((hM_d1 ⟨t, Ioo_subset_Icc_self ht, rfl⟩).trans (le_max_left _ _))
          (norm_nonneg _) (by positivity))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t _ =>
        (hCn_tend (projIcc 0 T hT.le t)).mul_const _)
  let H_tot_tilde : Icc 0 T → ℝ := fun t => (klDiv (ν t : Measure P) μ_tilde).toReal
  let H_x_tilde : Icc 0 T → ℝ := fun t => (klDiv (μ_spatial t : Measure V) μ_tilde_X).toReal
  let H_v_tilde : Icc 0 T → ℝ := fun t => H_tot_tilde t - H_x_tilde t
  let H_tot_tilde_ext : ℝ → ℝ := fun t => H_tot_tilde (projIcc 0 T hT.le t)
  let H_v_tilde_ext : ℝ → ℝ := fun t => H_v_tilde (projIcc 0 T hT.le t)
  have hδ_err_tend : Tendsto (fun n => |δ_n n * Real.log (δ_n n) + (1 - δ_n n) * Real.log (1 - δ_n n)|)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => δ_n n * Real.log (δ_n n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_mul_log.continuousAt.tendsto.comp hδ_t
    have h2 : Tendsto (fun n => (1 - δ_n n) * Real.log (1 - δ_n n)) atTop (𝓝 0) := by
      simpa [Function.comp_def, sub_zero, Real.log_one] using Real.continuous_mul_log.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ_t)
    simpa [abs_zero] using (h1.add h2).abs
  have hHt_n_tend : ∀ t : Icc 0 T, Tendsto (fun n => H_tot_n n t) atTop (𝓝 (H_tot_tilde t)) := by
    intro t
    have hzero : Tendsto (fun n => δ_n n * H_tot_tilde t +
        |δ_n n * Real.log (δ_n n) + (1 - δ_n n) * Real.log (1 - δ_n n)|) atTop (𝓝 0) := by
      simpa using (hδ_t.mul_const _).add hδ_err_tend
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ => norm_nonneg _) (fun n => by
        rw [Real.norm_eq_abs]
        exact (hmix_bds n t).1)
  have hHx_n_tend : ∀ t : Icc 0 T, Tendsto (fun n => H_x_n n t) atTop (𝓝 (H_x_tilde t)) := by
    intro t
    have hzero : Tendsto (fun n => δ_n n * H_x_tilde t +
        |δ_n n * Real.log (δ_n n) + (1 - δ_n n) * Real.log (1 - δ_n n)|) atTop (𝓝 0) := by
      simpa using (hδ_t.mul_const _).add hδ_err_tend
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ => norm_nonneg _) (fun n => by
        rw [Real.norm_eq_abs]
        dsimp only [H_x_n]
        rw [hreg_sp_eq n t]
        exact (hmix_bds n t).2)
  have hHv_n_tend : ∀ t : Icc 0 T, Tendsto (fun n => H_v_n n t) atTop (𝓝 (H_v_tilde t)) := fun t =>
    (hHt_n_tend t).sub (hHx_n_tend t)
  obtain ⟨M_η, hM_η⟩ := isCompact_Icc.bddAbove_image hη_cd.continuous.norm.continuousOn
  let B_η : ℝ := max M_η 0
  have hη_bd : ∀ t ∈ Ioo 0 T, ‖η t‖ ≤ B_η := fun t ht =>
    (hM_η ⟨t, Ioo_subset_Icc_self ht, rfl⟩).trans (le_max_left _ _)
  have hHt_bd : ∃ C_Ht : ℝ, 0 ≤ C_Ht ∧ ∀ t : Icc 0 T, |H_tot_tilde t| ≤ C_Ht := by
    have : CompactSpace (Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
    obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hHt_tot_cont.abs.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun t => (hC ⟨t, trivial, rfl⟩).trans (le_max_left _ _)⟩
  have hHx_bd : ∃ C_Hx : ℝ, 0 ≤ C_Hx ∧ ∀ t : Icc 0 T, |H_x_tilde t| ≤ C_Hx := by
    have : CompactSpace (Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
    obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hHt_x_cont.abs.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun t => (hC ⟨t, trivial, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨C_Ht, _, hC_Ht⟩ := hHt_bd
  obtain ⟨C_Hx, _, hC_Hx⟩ := hHx_bd
  have h_err_sup : ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ n : ℕ, |δ_n n * Real.log (δ_n n) + (1 - δ_n n) * Real.log (1 - δ_n n)| ≤ E₀ :=
    ⟨2, by positivity, fun n => by
      have hδ0 : 0 < δ_n n := by dsimp [δ_n]; positivity
      have hδ1 : δ_n n < 1 := by
        dsimp [δ_n]; rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1m : 0 < 1 - δ_n n := sub_pos.mpr hδ1
      have hkl_a : 0 ≤ klFun (δ_n n) := klFun_nonneg hδ0.le
      rw [klFun_apply] at hkl_a
      have hkl_b : 0 ≤ klFun (1 - δ_n n) := klFun_nonneg h1m.le
      rw [klFun_apply] at hkl_b
      have ha : -1 ≤ δ_n n * Real.log (δ_n n) ∧ δ_n n * Real.log (δ_n n) ≤ 0 :=
        ⟨by linarith [hkl_a], mul_nonpos_of_nonneg_of_nonpos hδ0.le (Real.log_nonpos hδ0.le hδ1.le)⟩
      have hb : -1 ≤ (1 - δ_n n) * Real.log (1 - δ_n n) ∧ (1 - δ_n n) * Real.log (1 - δ_n n) ≤ 0 :=
        ⟨by linarith [hkl_b], mul_nonpos_of_nonneg_of_nonpos h1m.le (Real.log_nonpos h1m.le (by linarith))⟩
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨E₀, hE₀, h_err_bd⟩ := h_err_sup
  have h_n_lim_L : Tendsto (fun n => ∫ t in Ioo 0 T, (H_tot_n_ext n t - H_σ_tilde + 1 * D_n_ext n t) * η t)
      atTop (𝓝 (∫ t in Ioo 0 T, (H_tot_tilde_ext t - H_σ_tilde + 1 * D_ext t) * η t)) := by
    let B_Ht : ℝ := (2 * C_Ht + E₀) + |H_σ_tilde| + (M_2 + ∫ y : V, ‖y‖ ^ 2 ∂(σ : Measure V))
    refine tendsto_integral_of_dominated_convergence (fun _ => B_Ht * B_η)
      (fun n => ((((hreg_Htot_c n).comp continuous_projIcc).sub continuous_const).add
        (continuous_const.mul ((hreg_Dc n).comp continuous_projIcc))).mul hη_cd.continuous |>.aestronglyMeasurable)
      (integrable_const _)
      (fun n => ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => by
        rw [norm_mul, Real.norm_eq_abs]
        have h_htn : |H_tot_n n (projIcc 0 T hT.le t)| ≤ 2 * C_Ht + E₀ := by
          have hm1 := (hmix_bds n (projIcc 0 T hT.le t)).1
          have h1 : |H_tot_n n (projIcc 0 T hT.le t)| ≤
              |H_tot_n n (projIcc 0 T hT.le t) - H_tot_tilde (projIcc 0 T hT.le t)| +
                |H_tot_tilde (projIcc 0 T hT.le t)| := by
            simpa [sub_add_cancel] using abs_add_le
              (H_tot_n n (projIcc 0 T hT.le t) - H_tot_tilde (projIcc 0 T hT.le t))
              (H_tot_tilde (projIcc 0 T hT.le t))
          have hδ1 : δ_n n ≤ 1 := by
            dsimp [δ_n]; rw [inv_le_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]
          have h2 : δ_n n * H_tot_tilde (projIcc 0 T hT.le t) ≤ C_Ht := by
            have := hC_Ht (projIcc 0 T hT.le t)
            have h3 := (abs_le.mp this).2
            exact (mul_le_mul hδ1 h3 ENNReal.toReal_nonneg zero_le_one).trans (by rw [one_mul])
          linarith [hm1, h1, h2, hC_Ht (projIcc 0 T hT.le t), h_err_bd n]
        have h_L : |H_tot_n_ext n t - H_σ_tilde + 1 * D_n_ext n t| ≤ B_Ht := by
          dsimp [B_Ht, H_tot_n_ext, D_n_ext]
          calc |H_tot_n n (projIcc 0 T hT.le t) - H_σ_tilde + 1 * D_n n (projIcc 0 T hT.le t)|
              ≤ |H_tot_n n (projIcc 0 T hT.le t) - H_σ_tilde| + |1 * D_n n (projIcc 0 T hT.le t)| := abs_add_le _ _
            _ ≤ (|H_tot_n n (projIcc 0 T hT.le t)| + |H_σ_tilde|) + |D_n n (projIcc 0 T hT.le t)| := by
                gcongr; exact abs_sub _ _; simp
            _ ≤ (2 * C_Ht + E₀ + |H_σ_tilde|) + (M_2 + ∫ y : V, ‖y‖ ^ 2 ∂(σ : Measure V)) := by
                gcongr; simpa [Real.norm_eq_abs] using hD_n_bd n _
        exact mul_le_mul h_L (hη_bd t ht) (norm_nonneg _) (by positivity))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t _ =>
        (((hHt_n_tend (projIcc 0 T hT.le t)).sub tendsto_const_nhds).add
          (tendsto_const_nhds.mul (hDn_tend (projIcc 0 T hT.le t)))).mul_const _)
  have h_n_lim_Hv : Tendsto (fun n => ∫ t in Ioo 0 T, (3 * H_v_n_ext n t) * η t)
      atTop (𝓝 (∫ t in Ioo 0 T, (3 * H_v_tilde_ext t) * η t)) := by
    let B_Hv : ℝ := 3 * ((2 * C_Ht + E₀) + (2 * C_Hx + E₀))
    refine tendsto_integral_of_dominated_convergence (fun _ => B_Hv * B_η)
      (fun n => ((continuous_const.mul ((hreg_Hv_c n).comp continuous_projIcc)).mul
        hη_cd.continuous).aestronglyMeasurable)
      (integrable_const _)
      (fun n => ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => by
        rw [norm_mul, Real.norm_eq_abs]
        have hδ1 : δ_n n ≤ 1 := by
          dsimp [δ_n]; rw [inv_le_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]
        have h_htn : |H_tot_n n (projIcc 0 T hT.le t)| ≤ 2 * C_Ht + E₀ := by
          have h1 : |H_tot_n n (projIcc 0 T hT.le t)| ≤
              |H_tot_n n (projIcc 0 T hT.le t) - H_tot_tilde (projIcc 0 T hT.le t)| +
                |H_tot_tilde (projIcc 0 T hT.le t)| := by
            simpa [sub_add_cancel] using abs_add_le
              (H_tot_n n (projIcc 0 T hT.le t) - H_tot_tilde (projIcc 0 T hT.le t))
              (H_tot_tilde (projIcc 0 T hT.le t))
          have h2 : δ_n n * H_tot_tilde (projIcc 0 T hT.le t) ≤ C_Ht :=
            (mul_le_mul hδ1 (abs_le.mp (hC_Ht _)).2 ENNReal.toReal_nonneg zero_le_one).trans (by rw [one_mul])
          linarith [(hmix_bds n (projIcc 0 T hT.le t)).1, h1, h2, hC_Ht (projIcc 0 T hT.le t), h_err_bd n]
        have h_hxn : |H_x_n n (projIcc 0 T hT.le t)| ≤ 2 * C_Hx + E₀ := by
          dsimp only [H_x_n]
          rw [hreg_sp_eq n (projIcc 0 T hT.le t)]
          have h1 : |(klDiv (μ_tilde_X.withDensity fun x => ENNReal.ofReal (smoothPerturbMarginal (δ_n n) (f_n n)
                (projIcc 0 T hT.le t).1 x)) μ_tilde_X).toReal| ≤
              |(klDiv (μ_tilde_X.withDensity fun x => ENNReal.ofReal (smoothPerturbMarginal (δ_n n) (f_n n)
                (projIcc 0 T hT.le t).1 x)) μ_tilde_X).toReal - H_x_tilde (projIcc 0 T hT.le t)| +
                |H_x_tilde (projIcc 0 T hT.le t)| := by
            simpa [sub_add_cancel] using abs_add_le
              ((klDiv (μ_tilde_X.withDensity fun x => ENNReal.ofReal (smoothPerturbMarginal (δ_n n) (f_n n)
                (projIcc 0 T hT.le t).1 x)) μ_tilde_X).toReal - H_x_tilde (projIcc 0 T hT.le t))
              (H_x_tilde (projIcc 0 T hT.le t))
          have h2 : δ_n n * H_x_tilde (projIcc 0 T hT.le t) ≤ C_Hx :=
            (mul_le_mul hδ1 (abs_le.mp (hC_Hx _)).2 ENNReal.toReal_nonneg zero_le_one).trans (by rw [one_mul])
          have hm2 := (hmix_bds n (projIcc 0 T hT.le t)).2
          linarith [hm2, h1, h2, hC_Hx (projIcc 0 T hT.le t), h_err_bd n]
        have h_L : |3 * H_v_n_ext n t| ≤ B_Hv := by
          dsimp [B_Hv, H_v_n_ext, H_v_n]
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h_htn h_hxn)) (by positivity)
        exact mul_le_mul h_L (hη_bd t ht) (norm_nonneg _) (by positivity))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t _ =>
        (tendsto_const_nhds.mul (hHv_n_tend (projIcc 0 T hT.le t))).mul_const _)
  have h_n_lim_Ctrl := hCtrl_tilde_integrable.2 η hη_cd hη_supp hη_sub hη_nn
  have hRHS_lim : Tendsto (fun n => ∫ t in Ioo 0 T, (3 * H_v_n_ext n t + Ctrl_n_ext n t) * η t)
      atTop (𝓝 (∫ t in Ioo 0 T, (3 * H_v_tilde_ext t + Ctrl_tilde_ext t) * η t)) := by
    have h_int_v_n : ∀ n, IntegrableOn (fun t => (3 * H_v_n_ext n t) * η t) (Ioo 0 T) volume := fun n =>
      (((continuous_const.mul ((hreg_Hv_c n).comp continuous_projIcc))).mul
        hη_cd.continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h_int_c_n : ∀ n, IntegrableOn (fun t => Ctrl_n_ext n t * η t) (Ioo 0 T) volume := fun n =>
      (((hreg_Ctrl_c n).comp continuous_projIcc).mul
        hη_cd.continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h_int_v_t : IntegrableOn (fun t => (3 * H_v_tilde_ext t) * η t) (Ioo 0 T) volume :=
      (((continuous_const.mul (hHt_v_cont.comp continuous_projIcc))).mul
        hη_cd.continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h_int_c_t : IntegrableOn (fun t => Ctrl_tilde_ext t * η t) (Ioo 0 T) volume :=
      (hCtrl_tilde_integrable.1.bdd_mul hη_cd.continuous.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioo hη_bd)).congr
        (Eventually.of_forall fun _ => mul_comm _ _)
    have hrew_n : ∀ n, (∫ t in Ioo 0 T, (3 * H_v_n_ext n t + Ctrl_n_ext n t) * η t) =
        (∫ t in Ioo 0 T, (3 * H_v_n_ext n t) * η t) + (∫ t in Ioo 0 T, Ctrl_n_ext n t * η t) := fun n => by
      simp_rw [add_mul]
      exact integral_add (h_int_v_n n) (h_int_c_n n)
    have hrew_t : (∫ t in Ioo 0 T, (3 * H_v_tilde_ext t + Ctrl_tilde_ext t) * η t) =
        (∫ t in Ioo 0 T, (3 * H_v_tilde_ext t) * η t) + (∫ t in Ioo 0 T, Ctrl_tilde_ext t * η t) := by
      simp_rw [add_mul]
      exact integral_add h_int_v_t h_int_c_t
    rw [hrew_t]
    exact (h_n_lim_Hv.add h_n_lim_Ctrl).congr fun n => (hrew_n n).symm
  have h_tilde_ineq2 : (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t) +
      (∫ t in Ioo 0 T, (H_tot_tilde_ext t - H_σ_tilde + 1 * D_ext t) * η t) ≤
      ∫ t in Ioo 0 T, (3 * H_v_tilde_ext t + Ctrl_tilde_ext t) * η t :=
    le_of_tendsto_of_tendsto' (h_n_lim_D2.add h_n_lim_L) hRHS_lim fun n =>
      (hreg_ineq n η hη_cd hη_supp hη_sub hη_nn).1
  have h_tilde_ineq1 : -(∫ t in Ioo 0 T, C_ext t * deriv η t) +
      (∫ t in Ioo 0 T, (H_tot_tilde_ext t - H_σ_tilde + 1 * D_ext t) * η t) ≤
      ∫ t in Ioo 0 T, (3 * H_v_tilde_ext t + Ctrl_tilde_ext t) * η t :=
    le_of_tendsto_of_tendsto' (h_n_lim_C1.add h_n_lim_L) hRHS_lim fun n =>
      (hreg_ineq n η hη_cd hη_supp hη_sub hη_nn).2
  -- Shift reference from `μ_tilde` back to `μ` via `hHv_eq` and `hshift_ae`
  have h_int_L_mu : IntegrableOn (fun t => (H_tot_ext t - H_σ + K * D_ext t) * η t) (Ioo 0 T) volume :=
    ((((hH_tot_cont.comp continuous_projIcc).sub continuous_const).add
      (continuous_const.mul (hD_cont.comp continuous_projIcc))).mul hη_cd.continuous).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have h_int_R_mu : IntegrableOn (fun t => (3 * H_v_ext t + Ctrl_ext t) * η t) (Ioo 0 T) volume := by
    have h1 : IntegrableOn (fun t => (3 * H_v_ext t) * η t) (Ioo 0 T) volume :=
      ((continuous_const.mul (hH_v_cont.comp continuous_projIcc)).mul
        hη_cd.continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h2 : IntegrableOn (fun t => Ctrl_ext t * η t) (Ioo 0 T) volume :=
      (hCtrl_int.bdd_mul hη_cd.continuous.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioo hη_bd)).congr
        (Eventually.of_forall fun _ => mul_comm _ _)
    refine (h1.add h2).congr (Eventually.of_forall fun t => ?_)
    dsimp only [Pi.add_apply]; ring
  have h_int_L_tilde : IntegrableOn (fun t => (H_tot_tilde_ext t - H_σ_tilde + 1 * D_ext t) * η t) (Ioo 0 T) volume :=
    ((((hHt_tot_cont.comp continuous_projIcc).sub continuous_const).add
      (continuous_const.mul (hD_cont.comp continuous_projIcc))).mul hη_cd.continuous).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have h_int_R_tilde : IntegrableOn (fun t => (3 * H_v_tilde_ext t + Ctrl_tilde_ext t) * η t) (Ioo 0 T) volume := by
    have h1 : IntegrableOn (fun t => (3 * H_v_tilde_ext t) * η t) (Ioo 0 T) volume :=
      ((continuous_const.mul (hHt_v_cont.comp continuous_projIcc)).mul
        hη_cd.continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h2 : IntegrableOn (fun t => Ctrl_tilde_ext t * η t) (Ioo 0 T) volume :=
      (hCtrl_tilde_integrable.1.bdd_mul hη_cd.continuous.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioo hη_bd)).congr
        (Eventually.of_forall fun _ => mul_comm _ _)
    refine (h1.add h2).congr (Eventually.of_forall fun t => ?_)
    dsimp only [Pi.add_apply]; ring
  have h_shift_int : (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) -
      ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t ≤
      (∫ t in Ioo 0 T, (H_tot_tilde_ext t - H_σ_tilde + 1 * D_ext t) * η t) -
        ∫ t in Ioo 0 T, (3 * H_v_tilde_ext t + Ctrl_tilde_ext t) * η t := by
    rw [← integral_sub h_int_L_mu h_int_R_mu, ← integral_sub h_int_L_tilde h_int_R_tilde]
    refine integral_mono_ae (h_int_L_mu.sub h_int_R_mu) (h_int_L_tilde.sub h_int_R_tilde) ?_
    filter_upwards [hshift_ae] with t ht
    have hpt : ((H_tot_ext t - H_σ + K * D_ext t) * η t - (3 * H_v_ext t + Ctrl_ext t) * η t) =
        ((H_tot (projIcc 0 T hT.le t) - H_σ + K * D (projIcc 0 T hT.le t)) -
          Ctrl (projIcc 0 T hT.le t) - 3 * H_v (projIcc 0 T hT.le t)) * η t := by
      dsimp [H_tot_ext, D_ext, H_v_ext, Ctrl_ext]; ring
    have hpt_t : ((H_tot_tilde_ext t - H_σ_tilde + 1 * D_ext t) * η t -
        (3 * H_v_tilde_ext t + Ctrl_tilde_ext t) * η t) =
        ((H_tot_tilde (projIcc 0 T hT.le t) - H_σ_tilde + D (projIcc 0 T hT.le t)) -
          Ctrl_tilde (projIcc 0 T hT.le t) - 3 * H_v_tilde (projIcc 0 T hT.le t)) * η t := by
      dsimp [H_tot_tilde_ext, D_ext, H_v_tilde_ext, Ctrl_tilde_ext]; ring
    have hHv_s : H_v (projIcc 0 T hT.le t) = H_v_tilde (projIcc 0 T hT.le t) :=
      hHv_eq (projIcc 0 T hT.le t)
    have ht' : (H_tot (projIcc 0 T hT.le t) - H_σ + K * D (projIcc 0 T hT.le t)) -
          Ctrl (projIcc 0 T hT.le t) ≤
        (H_tot_tilde (projIcc 0 T hT.le t) - H_σ_tilde + D (projIcc 0 T hT.le t)) -
          Ctrl_tilde (projIcc 0 T hT.le t) := ht
    rw [hpt, hpt_t, hHv_s]
    exact mul_le_mul_of_nonneg_right (by linarith [ht']) (hη_nn t)
  exact ⟨by linarith, by linarith⟩

/-- Existence form of **Lemma 4.3** (`lem:compact-comparison`), constructing `T_opt`. -/
theorem exists_optimal_map_compact_comparison {T : ℝ} (hT : 0 < T) {U : V → ℝ}
    (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (hμX2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(gibbsMeasure volume U hZ)) < ⊤)
    {K : ℝ} (hK : ∀ x v : V, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    {ρ : Z → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ p : Z, 0 ≤ ρ p)
    {F : Z → V} (hF_cd : ContDiff ℝ ∞ F) {R : ℝ}
    (hsupp : ∀ p : Z, p.2 ∉ closedBall (0 : P) R → ρ p = 0 ∧ F p = 0)
    (hmass : ∀ t ∈ Icc 0 T, (∫ z : P, ρ (t, z)) = 1)
    (hdiv : HasWeakDivergenceZero ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun p : Z => (ρ p, (ρ p • p.2.2, -(ρ p • gradient U p.2.1) + F p))))
    (haction : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)) < ⊤)
    {σ : ProbabilityMeasure V}
    (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    (hσ_ent : klDiv (σ : Measure V) (gibbsMeasure volume U hZ) ≠ ⊤)
    (ν : C(Icc 0 T, ProbabilityMeasure P))
    (hν : ∀ t : Icc 0 T, (ν t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ (t.1, z)))) :
    ∃ T_opt : Icc 0 T → V → V,
      (∀ t : Icc 0 T, Measurable (T_opt t) ∧
        ((ν t).map Prod.fst : Measure V).map (T_opt t) = (σ : Measure V) ∧
        (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure V)) =
          transportCost 2 ((ν t).map Prod.fst) σ) ∧
      (let μX : Measure V := gibbsMeasure volume U hZ
      let μ : Measure P := μX.prod (stdGaussian V)
      let μ_spatial : C(Icc 0 T, ProbabilityMeasure V) :=
        ⟨fun t => (ν t).map Prod.fst, (ProbabilityMeasure.continuous_map continuous_fst).comp ν.continuous⟩
      let D : Icc 0 T → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 (μ_spatial t) σ).toReal
      let D_ext : ℝ → ℝ := fun t => D (projIcc 0 T hT.le t)
      let C : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t z.1⟫ ∂(ν t : Measure P)
      let C_ext : ℝ → ℝ := fun t => C (projIcc 0 T hT.le t)
      let H_tot : Icc 0 T → ℝ := fun t => (klDiv (ν t : Measure P) μ).toReal
      let H_x : Icc 0 T → ℝ := fun t => (klDiv (μ_spatial t : Measure V) μX).toReal
      let H_v : Icc 0 T → ℝ := fun t => H_tot t - H_x t
      let H_σ : ℝ := (klDiv (σ : Measure V) μX).toReal
      let Ctrl : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪F (t.1, z), z.1 - T_opt t z.1⟫
      let H_tot_ext : ℝ → ℝ := fun t => H_tot (projIcc 0 T hT.le t)
      let H_v_ext : ℝ → ℝ := fun t => H_v (projIcc 0 T hT.le t)
      let Ctrl_ext : ℝ → ℝ := fun t => Ctrl (projIcc 0 T hT.le t)
      Continuous D ∧
      Continuous C ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt D_ext (C_ext t) t) ∧
      (∀ s t : Icc 0 T, D t - D s = ∫ r in s.1..t.1, C_ext r) ∧
      (∀ t : Icc 0 T, klDiv (ν t : Measure P) μ ≠ ⊤ ∧ klDiv (μ_spatial t : Measure V) μX ≠ ⊤) ∧
      Continuous H_tot ∧
      Continuous H_x ∧
      Continuous H_v ∧
      IntegrableOn Ctrl_ext (Ioo 0 T) volume ∧
      (∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
        (∀ t, 0 ≤ η t) →
        (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t) +
            (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
          ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t ∧
        -(∫ t in Ioo 0 T, C_ext t * deriv η t) +
            (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
          ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t)) := by
  let μ_spatial : C(Icc 0 T, ProbabilityMeasure V) :=
    ⟨fun t => (ν t).map Prod.fst, (ProbabilityMeasure.continuous_map continuous_fst).comp ν.continuous⟩
  have hmom2 : ∀ t : Icc 0 T, (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) < ⊤ := by
    intro t
    let R₀ : ℝ := max R 0
    have hν_null : (ν t : Measure P) (closedBall (0 : P) R₀)ᶜ = 0 := by
      rw [hν t, withDensity_apply _ measurableSet_closedBall.compl,
        ← lintegral_indicator measurableSet_closedBall.compl,
        lintegral_congr (fun z => show (closedBall (0 : P) R₀)ᶜ.indicator
            (fun z => ENNReal.ofReal (ρ (t.1, z))) z = 0 by
          by_cases hz : z ∈ (closedBall (0 : P) R₀)ᶜ
          · have hz' : z ∉ closedBall (0 : P) R := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
            simp [hz, (hsupp (t.1, z) hz').1]
          · simp [hz]),
        lintegral_zero]
    have hsp_eq : (μ_spatial t : Measure V) = (ν t : Measure P).map Prod.fst := by
      change ((ν t).map Prod.fst : Measure V) = _
      rw [ProbabilityMeasure.toMeasure_map]
    have hsp_null : (μ_spatial t : Measure V) (closedBall (0 : V) R₀)ᶜ = 0 := by
      rw [hsp_eq, Measure.map_apply measurable_fst measurableSet_closedBall.compl]
      refine measure_mono_null (fun z hz => fun hmem => ?_) hν_null
      exact hz (mem_closedBall_zero_iff.mpr ((norm_fst_le z).trans (mem_closedBall_zero_iff.mp hmem)))
    have h_le : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) ≤ (ENNReal.ofReal R₀) ^ 2 := by
      have h_ae : ∀ᵐ x ∂(μ_spatial t : Measure V), x ∈ closedBall (0 : V) R₀ := by
        rw [← compl_compl (closedBall (0 : V) R₀)]; exact compl_mem_ae_iff.mpr hsp_null
      calc (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_spatial t : Measure V))
          ≤ ∫⁻ _ : V, (ENNReal.ofReal R₀) ^ 2 ∂(μ_spatial t : Measure V) := by
            refine lintegral_mono_ae (h_ae.mono fun x hx => ?_)
            rw [ENNReal.rpow_two]
            exact pow_le_pow_left' (by
              simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (mem_closedBall_zero_iff.mp hx)) 2
        _ = (ENNReal.ofReal R₀) ^ 2 := by rw [lintegral_const, measure_univ, mul_one]
    exact lt_of_le_of_lt h_le (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hac : ∀ t : Icc 0 T, (μ_spatial t : Measure V) ≪ volume := by
    intro t
    let toLp_cm : ContinuousMap P P2 :=
      ⟨WithLp.toLp 2, (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous⟩
    have hν_lp_ac : (((ν t).map toLp_cm : ProbabilityMeasure P2) : Measure P2) ≪ volume := by
      have hρ_m : Measurable (fun z : P => ρ (t.1, z)) :=
        (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      rw [ProbabilityMeasure.toMeasure_map, hν t]
      change Measure.map (WithLp.toLp 2) (volume.withDensity fun z => ENNReal.ofReal (ρ (t.1, z))) ≪ volume
      rw [map_toLp_withDensity_eq (fun z : P => ρ (t.1, z)) hρ_m]
      exact withDensity_absolutelyContinuous _ _
    have h1 := spatial_marginal_absolutelyContinuous_of_phase ((ν t).map toLp_cm) hν_lp_ac
    have hrew : (((ν t).map toLp_cm).map (fun z : P2 => z.fst) : Measure V) =
        (μ_spatial t : Measure V) := by
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map (WithLp.continuous_fst 2 V V).measurable toLp_cm.continuous.measurable]
      rfl
    rwa [hrew] at h1
  have hex : ∀ t : Icc 0 T, ∃ T_t : V → V, Measurable T_t ∧
      (μ_spatial t : Measure V).map T_t = (σ : Measure V) ∧
      (∫⁻ x : V, edist x (T_t x) ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) =
        transportCost 2 (μ_spatial t) σ := fun t => by
    obtain ⟨T_t, h1, h2, h3, _⟩ := exists_optimal_map_ae_unique (μ_spatial t) σ (hmom2 t) hσ2 (hac t)
    exact ⟨T_t, h1, h2, h3⟩
  let T_opt : Icc 0 T → V → V := fun t => Classical.choose (hex t)
  have hT_props : ∀ t : Icc 0 T, Measurable (T_opt t) ∧
      ((ν t).map Prod.fst : Measure V).map (T_opt t) = (σ : Measure V) ∧
      (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure V)) =
        transportCost 2 ((ν t).map Prod.fst) σ := fun t => Classical.choose_spec (hex t)
  exact ⟨T_opt, hT_props, compact_comparison hT hU hZ hμX2 hK hρ_cd hρ_nn hF_cd hsupp hmass
    hdiv haction hσ2 hσ_ent ν hν T_opt (fun t => (hT_props t).1) (fun t => (hT_props t).2.1)
    (fun t => (hT_props t).2.2)⟩

end MainTheorems

end SpaceTimeHWI.Kinetic

end
