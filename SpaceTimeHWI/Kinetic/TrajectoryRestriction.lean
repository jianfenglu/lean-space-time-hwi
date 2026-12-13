/-
Restriction of controlled superposition path laws to bounded trajectories.
-/
module

public import SpaceTimeHWI.Kinetic.CharacteristicPDE
public import SpaceTimeHWI.Kinetic.SuperpositionAssembly
public import SpaceTimeHWI.Kinetic.CurveDensity
public import SpaceTimeHWI.Frozen.EntropyChain
public import SpaceTimeHWI.Probability.Marginal
public import SpaceTimeHWI.Probability.EntropyConvergence
public import SpaceTimeHWI.Transport.TotalVariationWasserstein
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounded-trajectory restriction for Theorem A.7 (Step 1)

Conditioning a superposition probability measure `Q` on `C(Icc 0 T, P)` onto
bounded trajectories `pathBall d hT R` yields compactly supported, `W₂`-continuous
controlled curves solving the weak continuity equation, together with uniform
weighted `L¹` and `W₂` convergence, quadratic action convergence, space-time
`L¹` current convergence, and pointwise and `L¹(0, T)` total and spatial
marginal entropy convergence as `R → ∞`.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace Topology
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Transport
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open scoped ENNReal ContDiff Distributions Topology RealInnerProductSpace

namespace SpaceTimeHWI.Kinetic

section PathBallHelpers

/-- Closed ball of continuous trajectories on `[0, T]` with phase-space
Euclidean norm uniformly bounded by `R`. -/
@[expose] def pathBall (d : ℕ) {T : ℝ} (_hT : 0 ≤ T) (R : ℝ) :
    Set C(Icc 0 T, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {γ | ∀ t : Icc 0 T, ‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2 ≤ R ^ 2}

theorem isClosed_pathBall (d : ℕ) {T : ℝ} (hT : 0 ≤ T) (R : ℝ) :
    IsClosed (pathBall d hT R) := by
  have heq : pathBall d hT R =
      ⋂ t : Icc 0 T,
        {γ : C(Icc 0 T, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) |
          ‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2 ≤ R ^ 2} := by
    ext γ; simp [pathBall]
  rw [heq]
  refine isClosed_iInter fun t => ?_
  have hcont : Continuous
      (fun γ : C(Icc 0 T, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
        ‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2) := by
    have heval : Continuous
        (fun γ : C(Icc 0 T, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) => γ t) :=
      continuous_eval_const t
    exact ((continuous_fst.comp heval).norm.pow 2).add ((continuous_snd.comp heval).norm.pow 2)
  exact isClosed_Iic.preimage hcont

theorem measurableSet_pathBall (d : ℕ) {T : ℝ} (hT : 0 ≤ T) (R : ℝ) :
    MeasurableSet (pathBall d hT R) :=
  (isClosed_pathBall d hT R).measurableSet

theorem pathBall_mono (d : ℕ) {T : ℝ} (hT : 0 ≤ T) {R₁ R₂ : ℝ} (h1 : 0 ≤ R₁) (h12 : R₁ ≤ R₂) :
    pathBall d hT R₁ ⊆ pathBall d hT R₂ := by
  intro γ hγ t
  exact (hγ t).trans (pow_le_pow_left₀ h1 h12 2)

theorem tendsto_measure_pathBall {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (Q : ProbabilityMeasure C(Icc 0 T, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun R : ℝ => (Q : Measure _) (pathBall d hT R)) atTop (𝓝 1) := by
  have hiUnion : (⋃ n : ℕ, pathBall d hT (n : ℝ)) = univ := by
    ext γ
    simp only [mem_iUnion, mem_univ, iff_true]
    have hcont : Continuous (fun t : Icc 0 T => ‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2) :=
      ((continuous_fst.comp γ.continuous).norm.pow 2).add
        ((continuous_snd.comp γ.continuous).norm.pow 2)
    obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hcont.continuousOn
    obtain ⟨N, hN⟩ := exists_nat_ge (max B 1)
    refine ⟨N, fun t => ?_⟩
    have ht1 : ‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2 ≤ B := hB ⟨t, mem_univ t, rfl⟩
    have h1N : (1 : ℝ) ≤ N := (le_max_right B 1).trans hN
    have hBN : B ≤ (N : ℝ) := (le_max_left B 1).trans hN
    nlinarith
  have hseq : Tendsto (fun n : ℕ => (Q : Measure _) (pathBall d hT (n : ℝ))) atTop (𝓝 1) := by
    have hm : Monotone (fun n : ℕ => pathBall d hT (n : ℝ)) :=
      fun m n hmn => pathBall_mono d hT (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn)
    simpa only [Function.comp_def, hiUnion, measure_univ] using
      tendsto_measure_iUnion_atTop (μ := (Q : Measure _)) hm
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hseq).1 a ha)
    refine eventually_atTop.mpr ⟨(N : ℝ), fun R hR => ?_⟩
    exact lt_of_lt_of_le (hN N le_rfl)
      (measure_mono (pathBall_mono d hT (Nat.cast_nonneg N) hR))
  · exact Eventually.of_forall fun R => lt_of_le_of_lt prob_le_one hb

end PathBallHelpers

section ElementaryHelpers

private theorem ae_le_of_withDensity_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hle : μ.withDensity (fun x => ENNReal.ofReal (f x)) ≤
      μ.withDensity (fun x => ENNReal.ofReal (g x))) :
    ∀ᵐ x ∂μ, f x ≤ g x := by
  let f₀ := hf.aemeasurable.mk f
  let g₀ := hg.aemeasurable.mk g
  let A : Set α := {x | g₀ x < f₀ x}
  have hAm : MeasurableSet A :=
    measurableSet_lt hg.aemeasurable.measurable_mk hf.aemeasurable.measurable_mk
  have hint_le : (∫ x in A, f x ∂μ) ≤ ∫ x in A, g x ∂μ := by
    have hLHS : ENNReal.ofReal (∫ x in A, f x ∂μ) =
        μ.withDensity (fun x => ENNReal.ofReal (f x)) A := by
      rw [withDensity_apply _ hAm,
        ← ofReal_integral_eq_lintegral_ofReal hf.restrict (ae_restrict_of_ae hf0)]
    have hRHS : ENNReal.ofReal (∫ x in A, g x ∂μ) =
        μ.withDensity (fun x => ENNReal.ofReal (g x)) A := by
      rw [withDensity_apply _ hAm,
        ← ofReal_integral_eq_lintegral_ofReal hg.restrict (ae_restrict_of_ae hg0)]
    have hle_enn : ENNReal.ofReal (∫ x in A, f x ∂μ) ≤ ENNReal.ofReal (∫ x in A, g x ∂μ) := by
      rw [hLHS, hRHS]
      exact hle A
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (ae_restrict_of_ae hg0))).mp hle_enn
  have hsub_zero : (∫ x in A, (f₀ x - g₀ x) ∂μ) = 0 := by
    have h_ae : (fun x => f₀ x - g₀ x) =ᵐ[μ.restrict A] fun x => f x - g x := by
      filter_upwards [ae_restrict_of_ae hf.aemeasurable.ae_eq_mk,
        ae_restrict_of_ae hg.aemeasurable.ae_eq_mk] with x hfx hgx
      simp [f₀, g₀, hfx, hgx]
    have h_nonneg : ∀ᵐ x ∂μ.restrict A, 0 ≤ f₀ x - g₀ x := by
      filter_upwards [ae_restrict_mem hAm] with x hx
      exact sub_nonneg.mpr (le_of_lt hx)
    have h_le0 : (∫ x in A, (f₀ x - g₀ x) ∂μ) ≤ 0 := by
      rw [integral_congr_ae h_ae, integral_sub hf.restrict hg.restrict]
      exact sub_nonpos.mpr hint_le
    exact le_antisymm h_le0 (integral_nonneg_of_ae h_nonneg)
  have hsub_int : Integrable (fun x => f₀ x - g₀ x) (μ.restrict A) :=
    ((hf.congr hf.aemeasurable.ae_eq_mk).sub (hg.congr hg.aemeasurable.ae_eq_mk)).restrict
  have hsub_ae : (fun x => f₀ x - g₀ x) =ᵐ[μ.restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.mono (ae_restrict_mem hAm) fun _ hx => sub_nonneg.mpr (le_of_lt hx))
      hsub_int).mp hsub_zero
  have hA0 : μ A = 0 := by
    rw [← Measure.restrict_apply_univ (μ := μ) A]
    by_contra hne
    have h_empty : ∀ᵐ x ∂μ.restrict A, False := by
      filter_upwards [ae_restrict_mem hAm, hsub_ae] with x hx h0
      have : f₀ x - g₀ x = 0 := h0
      exact absurd (sub_pos.mpr hx) (by linarith)
    exact hne (measure_mono_null (fun _ _ => by simp) (ae_iff.mp h_empty))
  have hnotA : ∀ᵐ x ∂μ, x ∉ A := ae_iff.mpr (by simpa [A] using hA0)
  filter_upwards [hnotA, hf.aemeasurable.ae_eq_mk, hg.aemeasurable.ae_eq_mk] with x hnx hfx hgx
  rw [hfx, hgx]
  exact not_lt.mp hnx

private theorem neg_exp_neg_one_le_mul_log {r : ℝ} (hr : 0 ≤ r) :
    -Real.exp (-1) ≤ r * Real.log r := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp [(Real.exp_pos (-1)).le]
  · have hpos : 0 < (Real.exp 1 * r)⁻¹ := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' hrpos.ne', Real.log_exp] at hlog
    have hdiv : -(Real.log r) ≤ (Real.exp 1 * r)⁻¹ := by linarith
    have hmul : -(Real.log r) * r ≤ Real.exp (-1) := by
      refine (mul_le_mul_of_nonneg_right hdiv hrpos.le).trans_eq ?_
      rw [mul_inv_rev, mul_comm r⁻¹ (Real.exp 1)⁻¹, mul_assoc, inv_mul_cancel₀ hrpos.ne',
        mul_one, ← Real.exp_neg]
    linarith

private theorem mul_max_log_zero_le {r : ℝ} (hr : 0 ≤ r) :
    r * max (Real.log r) 0 ≤ klFun r + r + Real.exp (-1) := by
  rw [klFun_apply]
  have hlow := neg_exp_neg_one_le_mul_log hr
  rcases le_or_gt (Real.log r) 0 with hlog | hlog
  · rw [max_eq_right hlog, mul_zero]; linarith
  · rw [max_eq_left hlog.le]; linarith [(Real.exp_pos (-1)).le]

private theorem integrable_two_norm_of_lintegral_sq_lt_top {α E : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] {f : α → E}
    (hfm : AEStronglyMeasurable f μ)
    (hsq : (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) < ⊤) :
    Integrable f μ := by
  have h1 : Integrable (fun x => (1 : ℝ) + ‖f x‖ ^ 2) μ := by
    have hfin : (∫⁻ x, ENNReal.ofReal (1 + ‖f x‖ ^ 2) ∂μ) < ⊤ := by
      have hle : ∀ x, ENNReal.ofReal (1 + ‖f x‖ ^ 2) ≤ 1 + ENNReal.ofReal (‖f x‖ ^ 2) := fun x => by
        rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
      refine (lintegral_mono hle).trans_lt ?_
      rw [lintegral_add_left measurable_const]
      exact ENNReal.add_lt_top.mpr ⟨by simp [measure_lt_top], hsq⟩
    refine ⟨(aestronglyMeasurable_const.add (hfm.norm.pow 2)), ?_⟩
    change (∫⁻ x, ‖1 + ‖f x‖ ^ 2‖ₑ ∂μ) < ⊤
    refine (lintegral_mono fun x => ?_).trans_lt hfin
    rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
  refine h1.mono' hfm (Eventually.of_forall fun x => ?_)
  nlinarith [norm_nonneg (f x)]

private theorem continuous_eval_law {a b : ℝ} (_hab : a ≤ b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μP : ProbabilityMeasure C(Icc a b, E)) :
    Continuous (fun t : Icc a b => μP.map (fun γ : C(Icc a b, E) => γ t)) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro φ
  have h_eq (t : Icc a b) :
      (∫ x, φ x ∂(μP.map (fun γ : C(Icc a b, E) => γ t) : Measure E)) =
        ∫ γ, φ (γ t) ∂(μP : Measure C(Icc a b, E)) :=
    integral_map (ContinuousMap.measurable_eval t).aemeasurable φ.continuous.aestronglyMeasurable
  simp_rw [h_eq]
  refine continuous_of_dominated
    (bound := fun _ : C(Icc a b, E) => ‖φ‖)
    (fun t => (φ.continuous.comp (continuous_eval_const t)).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun γ => φ.norm_coe_le_norm _)
    (integrable_const _)
    (Eventually.of_forall fun γ => ?_)
  exact φ.continuous.comp γ.continuous

private theorem withDensity_mul_of_pos {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {w : α → ℝ} (hwm : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    {g : α → ℝ} (hgm : Measurable g) :
    (μ.withDensity (fun x => ENNReal.ofReal (w x))).withDensity
      (fun x => ENNReal.ofReal (g x)) =
      μ.withDensity (fun x => ENNReal.ofReal (w x * g x)) := by
  rw [← withDensity_mul μ hwm.ennreal_ofReal hgm.ennreal_ofReal]
  refine withDensity_congr_ae (Eventually.of_forall fun x => ?_)
  change ENNReal.ofReal (w x) * ENNReal.ofReal (g x) = ENNReal.ofReal (w x * g x)
  rw [ENNReal.ofReal_mul (hw0 x)]

private theorem action_ratio_smul_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℝ} (hr : 0 ≤ r) (v : V) :
    (‖r • v‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal r = ENNReal.ofReal r * ENNReal.ofReal (‖v‖ ^ 2) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp
  · have hne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    have hlt0 : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
    have hsq_v : (‖v‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
      rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, coe_nnNorm]
    have hnn : (‖r • v‖₊ : ℝ≥0∞) ^ 2 = (ENNReal.ofReal r) ^ 2 * ENNReal.ofReal (‖v‖ ^ 2) := by
      rw [nnNorm_smul, Real.nnNorm_of_nonneg hpos.le, ENNReal.coe_mul, mul_pow,
        ENNReal.ofReal_eq_coe_nnreal hpos.le, hsq_v]
    rw [hnn, sq, ENNReal.mul_div_right_comm, ENNReal.mul_div_cancel_right hne0 hlt0]

private theorem integrable_of_lintegral_ofReal_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hfin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ⊤) :
    Integrable f μ := by
  refine ⟨hf, ?_⟩
  change (∫⁻ x, ‖f x‖ₑ ∂μ) < ⊤
  refine (lintegral_congr_ae (hf0.mono fun x hx => ?_)).symm.trans_lt hfin
  rw [← ofReal_norm, Real.norm_of_nonneg hx]

private theorem abs_sub_split_bound {p a b : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (ha : 0 ≤ a) (hle : p * a ≤ b) :
    |a - b| ≤ (p⁻¹ - 1) * (p * a) + (b - p * a) := by
  have hpr : p * a ≤ a := mul_le_of_le_one_left ha hp1
  have hmul : (p⁻¹ - 1) * (p * a) = a - p * a := by
    rw [sub_mul, inv_mul_cancel_left₀ hp.ne', one_mul]
  rw [hmul]
  calc
    |a - b| = |(a - p * a) - (b - p * a)| := by ring_nf
    _ ≤ |a - p * a| + |b - p * a| := abs_sub _ _
    _ = (a - p * a) + (b - p * a) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hpr), abs_of_nonneg (sub_nonneg.mpr hle)]

end ElementaryHelpers

section Restriction

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P
local notation "Phase" => WithLp 2 P

private theorem pathBall_comp_eq_norm_sq {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Icc 0 T, P)) :
    (⨆ t : Icc 0 T, ENNReal.ofReal (‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2)) =
      ENNReal.ofReal (‖ContinuousMap.comp
        ⟨(WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.toContinuousLinearMap,
          (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous⟩ γ‖ ^ 2) := by
  let L_lp : P →L[ℝ] Phase := (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.toContinuousLinearMap
  let γ_lp : C(Icc 0 T, Phase) := ContinuousMap.comp ⟨L_lp, L_lp.continuous⟩ γ
  have hle : (⨆ t : Icc 0 T, ENNReal.ofReal (‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2)) ≤
      ENNReal.ofReal (‖γ_lp‖ ^ 2) := by
    refine iSup_le fun t => ENNReal.ofReal_le_ofReal ?_
    have heq : ‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2 = ‖L_lp (γ t)‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
    rw [heq]
    exact pow_le_pow_left₀ (norm_nonneg _) (γ_lp.norm_coe_le_norm t) 2
  have hge : ENNReal.ofReal (‖γ_lp‖ ^ 2) ≤
      ⨆ t : Icc 0 T, ENNReal.ofReal (‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2) := by
    have hcont : Continuous (fun t : Icc 0 T => ‖γ_lp t‖) := γ_lp.continuous.norm
    obtain ⟨t₀, _, ht₀⟩ := (isCompact_univ : IsCompact (univ : Set (Icc 0 T))).exists_isMaxOn
      ⟨⟨0, le_rfl, hT⟩, mem_univ _⟩ hcont.continuousOn
    have hnorm_eq : ‖γ_lp‖ ≤ ‖γ_lp t₀‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s => ht₀ (mem_univ s)
    have hsq_le : ‖γ_lp‖ ^ 2 ≤ ‖(γ t₀).1‖ ^ 2 + ‖(γ t₀).2‖ ^ 2 := by
      have heq : ‖(γ t₀).1‖ ^ 2 + ‖(γ t₀).2‖ ^ 2 = ‖γ_lp t₀‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
      rw [heq]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_eq 2
    exact (ENNReal.ofReal_le_ofReal hsq_le).trans
      (le_iSup (fun t : Icc 0 T => ENNReal.ofReal (‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2)) t₀)
  exact le_antisymm hle hge

/-- Conditioned probability law on `C(Icc 0 T, P)` supported on `pathBall d hT R`. -/
private noncomputable def condPathProb {T : ℝ} (hT : 0 ≤ T)
    (Q : ProbabilityMeasure C(Icc 0 T, P)) (R : ℝ)
    (hne : (Q : Measure C(Icc 0 T, P)) (pathBall d hT R) ≠ 0) :
    ProbabilityMeasure C(Icc 0 T, P) :=
  ⟨(Q : Measure C(Icc 0 T, P))[|pathBall d hT R],
    ProbabilityTheory.cond_isProbabilityMeasure hne⟩

private theorem condPathProb_eq_smul_restrict {T : ℝ} (hT : 0 ≤ T)
    (Q : ProbabilityMeasure C(Icc 0 T, P)) (R : ℝ)
    (hne : (Q : Measure C(Icc 0 T, P)) (pathBall d hT R) ≠ 0) :
    (condPathProb hT Q R hne : Measure C(Icc 0 T, P)) =
      ENNReal.ofReal ((Q : Measure C(Icc 0 T, P)) (pathBall d hT R)).toReal⁻¹ •
        ((Q : Measure C(Icc 0 T, P)).restrict (pathBall d hT R)) := by
  refine Measure.ext fun s hs => ?_
  have hlt : (Q : Measure C(Icc 0 T, P)) (pathBall d hT R) ≠ ⊤ := measure_ne_top _ _
  have hpos : 0 < ((Q : Measure C(Icc 0 T, P)) (pathBall d hT R)).toReal :=
    ENNReal.toReal_pos hne hlt
  change ((Q : Measure C(Icc 0 T, P))[|pathBall d hT R]) s = _
  rw [ProbabilityTheory.cond_apply (measurableSet_pathBall d hT R) (Q : Measure _) s,
    smul_apply, smul_eq_mul, Measure.restrict_apply hs, inter_comm,
    ← ENNReal.ofReal_toReal hlt, ← ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_toReal hlt]

open Classical in
private theorem restricted_per_R_properties
    {T : ℝ} (hT : 0 ≤ T) (U : V → ℝ) (_hU : ContDiff ℝ ∞ U)
    (μ_X : Measure V) [IsProbabilityMeasure μ_X]
    (μ : Measure P) [IsProbabilityMeasure μ]
    (hμ_prod : μ = μ_X.prod (stdGaussian V))
    (w : P → ℝ) (hw_m : Measurable w) (hw_pos : ∀ z, 0 < w z)
    (hμ_eq : μ = volume.withDensity (fun z => ENNReal.ofReal (w z)))
    (ν : C(Icc 0 T, ProbabilityMeasure P)) (f : Z → ℝ) (hf_m : Measurable f)
    (hf0 : ∀ p, 0 ≤ f p) (hf_props : ∀ t, Integrable (fun z => f (t, z)) μ ∧
      (∫ z, f (t, z) ∂μ) = 1 ∧ μ.withDensity (fun z => ENNReal.ofReal (f (t, z))) = (ν (projIcc 0 T hT t) : Measure P))
    (ρ : Z → ℝ) (hρ_def : ρ = fun p => w p.2 * f p)
    (F : Z → V) (A : Z → V) (hA : Measurable A)
    (hFA : F =ᵐ[(volume.restrict (Ioo 0 T)).prod volume] fun p => ρ p • A p)
    (Q : ProbabilityMeasure C(Icc 0 T, P))
    (hQ_marg : ∀ t : Icc 0 T, Q.map (fun γ => γ t) = ν t)
    (hQ_char : ∀ᵐ γ ∂(Q : Measure C(Icc 0 T, P)),
      AbsolutelyContinuousOnInterval (fun t => γ (projIcc 0 T hT t)) 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt (fun s => γ (projIcc 0 T hT s))
          ((γ (projIcc 0 T hT t)).2, -gradient U (γ (projIcc 0 T hT t)).1 + A (t, γ (projIcc 0 T hT t))) t)
    (hact_orig_fin : (∫⁻ p, ENNReal.ofReal (‖A p‖ ^ 2) ∂occupationMeasure hT ν) < ⊤)
    (J : Z → Z) (hJ_def : J = fun p => (ρ p, (ρ p • p.2.2, -ρ p • gradient U p.2.1 + F p)))
    (hweak_loc : LocallyIntegrableOn J
      (⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ : Opens Z) volume)
    (M0 : ℝ) (hM0 : ∀ t : Icc 0 T, klDiv (ν t : Measure P) μ ≠ ⊤ ∧ (klDiv (ν t : Measure P) μ).toReal ≤ M0)
    (R : ℝ) (hR0 : 0 ≤ R)
    (hhalf : (1 / 2 : ℝ≥0∞) < (Q : Measure C(Icc 0 T, P)) (pathBall d hT R))
    (hne : (Q : Measure C(Icc 0 T, P)) (pathBall d hT R) ≠ 0) :
    let QR := condPathProb hT Q R hne
    let νR : C(Icc 0 T, ProbabilityMeasure P) := ⟨fun t => QR.map (fun γ => γ t), continuous_eval_law hT QR⟩
    let f_raw : Z → ℝ := fun p =>
      ((probabilityCurveKernel hT νR).rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let gR : Icc 0 T → P → ℝ := fun t z => if z ∈ Metric.closedBall (0 : P) R then f_raw (t.1, z) else 0
    let g_ext : Z → ℝ := fun p => if p.2 ∈ Metric.closedBall (0 : P) R then f_raw p else 0
    let qR : Icc 0 T → V → ℝ := fun t x => ∫ v, gR t (x, v) ∂(stdGaussian V)
    let ρR : Z → ℝ := fun p => w p.2 * g_ext p
    let FR : Z → V := fun p => ρR p • A p
    let pR : ℝ := ((Q : Measure C(Icc 0 T, P)) (pathBall d hT R)).toReal
    let M_ent : ℝ := 2 * (M0 + 1 + Real.exp (-1)) + 2 * Real.log 2 + 1
    let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    (1 / 2 : ℝ) ≤ pR ∧ pR ≤ 1 ∧
    (∀ t : Icc 0 T, (νR t : Measure P) ≤ ENNReal.ofReal pR⁻¹ • (ν t : Measure P)) ∧
    (∀ t : Icc 0 T, (νR t : Measure P) (Metric.closedBall (0 : P) R)ᶜ = 0) ∧
    (∀ t : Icc 0 T, (∀ z, 0 ≤ gR t z) ∧ Integrable (gR t) μ ∧ (∫ z, gR t z ∂μ) = 1 ∧
      (νR t : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (gR t z)) ∧
      ∀ᵐ z ∂μ, gR t z ≤ pR⁻¹ * f (t.1, z)) ∧
    (∀ t : Icc 0 T, (∀ x, 0 ≤ qR t x) ∧ Integrable (qR t) μ_X ∧ (∫ x, qR t x ∂μ_X) = 1 ∧
      (νR t : Measure P).fst = μ_X.withDensity (fun x => ENNReal.ofReal (qR t x)) ∧
      ∀ᵐ x ∂μ_X, qR t x ≤ pR⁻¹ * (∫ v, f (t.1, (x, v)) ∂(stdGaussian V))) ∧
    (Measurable ρR ∧ Measurable FR ∧
      (∀ p, 0 ≤ ρR p) ∧ (∀ p, ρR p = 0 → FR p = 0) ∧
      (∀ p, p.2 ∉ Metric.closedBall (0 : P) R → ρR p = 0 ∧ FR p = 0) ∧
      (∀ t : Icc 0 T, (νR t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρR (t.1, z))))) ∧
    (∀ t : Icc 0 T, Tendsto (fun s => wasserstein 2 ((νR s).map (WithLp.toLp 2))
      ((νR t).map (WithLp.toLp 2))) (𝓝 t) (𝓝 0)) ∧
    HasWeakDivergenceZero Ω volume
      (fun p => (ρR p, (ρR p • p.2.2, -(ρR p • gradient U p.2.1) + FR p))) ∧
    ((∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p)) < ⊤) ∧
    (∀ t : Icc 0 T, klDiv (νR t : Measure P) μ ≠ ⊤ ∧
      (klDiv (νR t : Measure P) μ).toReal ≤ M_ent ∧
      klDiv ((νR t : Measure P).fst) μ_X ≠ ⊤ ∧
      (klDiv ((νR t : Measure P).fst) μ_X).toReal ≤ M_ent) ∧
    (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p)) =
      ((Q : Measure C(Icc 0 T, P)) (pathBall d hT R))⁻¹ *
        ∫⁻ t in Ioo 0 T, ∫⁻ γ in pathBall d hT R,
          ENNReal.ofReal (‖A (t, γ (projIcc 0 T hT t))‖ ^ 2) ∂(Q : Measure C(Icc 0 T, P)) := by
  intro QR νR f_raw gR g_ext qR ρR FR pR M_ent Ω
  have hpR_lt : (Q : Measure C(Icc 0 T, P)) (pathBall d hT R) ≠ ⊤ := measure_ne_top _ _
  have hpR_pos : 0 < pR := ENNReal.toReal_pos hne hpR_lt
  have hpR_half : (1 / 2 : ℝ) ≤ pR := by
    have h1 : (1 / 2 : ℝ≥0∞).toReal ≤ ((Q : Measure C(Icc 0 T, P)) (pathBall d hT R)).toReal :=
      ENNReal.toReal_mono hpR_lt hhalf.le
    simpa using h1
  have hpR_one : pR ≤ 1 := by
    have h1 : (Q : Measure C(Icc 0 T, P)) (pathBall d hT R) ≤ 1 := prob_le_one
    simpa [pR] using ENNReal.toReal_mono (by simp) h1
  have hQR_le : (QR : Measure C(Icc 0 T, P)) ≤ ENNReal.ofReal pR⁻¹ • (Q : Measure C(Icc 0 T, P)) := by
    change (condPathProb hT Q R hne : Measure C(Icc 0 T, P)) ≤ _
    rw [condPathProb_eq_smul_restrict]
    exact smul_mono_right _ Measure.restrict_le_self
  have hνR_le (t : Icc 0 T) : (νR t : Measure P) ≤ ENNReal.ofReal pR⁻¹ • (ν t : Measure P) := by
    change (QR.map (fun γ : C(Icc 0 T, P) => γ t) : Measure P) ≤ _
    rw [ProbabilityMeasure.toMeasure_map, ← hQ_marg t, ProbabilityMeasure.toMeasure_map]
    refine (Measure.map_mono hQR_le (ContinuousMap.measurable_eval t)).trans_eq ?_
    exact Measure.map_smul _ (ContinuousMap.measurable_eval t).aemeasurable
  have hQR_ball : (QR : Measure C(Icc 0 T, P)) (pathBall d hT R)ᶜ = 0 := by
    change (condPathProb hT Q R hne : Measure C(Icc 0 T, P)) (pathBall d hT R)ᶜ = 0
    rw [condPathProb_eq_smul_restrict, smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_pathBall d hT R).compl]
    simp
  have hνR_ball (t : Icc 0 T) : (νR t : Measure P) (Metric.closedBall (0 : P) R)ᶜ = 0 := by
    change (QR.map (fun γ : C(Icc 0 T, P) => γ t) : Measure P) (Metric.closedBall (0 : P) R)ᶜ = 0
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (ContinuousMap.measurable_eval t)
        Metric.isClosed_closedBall.measurableSet.compl]
    refine measure_mono_null (fun γ hγ => ?_) hQR_ball
    intro hmem
    apply hγ
    have hsq : ‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2 ≤ R ^ 2 := hmem t
    have h1 : ‖(γ t).1‖ ≤ R := by nlinarith [norm_nonneg (γ t).1, norm_nonneg (γ t).2]
    have h2 : ‖(γ t).2‖ ≤ R := by nlinarith [norm_nonneg (γ t).1, norm_nonneg (γ t).2]
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le h1 h2
  have hνR_ac (t : Icc 0 T) : (νR t : Measure P) ≪ μ := by
    refine Measure.AbsolutelyContinuous.trans (Measure.absolutelyContinuous_of_le_smul (hνR_le t)) ?_
    have hνt_eq : (ν t : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (f (t.1, z))) := by
      have hp := (hf_props t.1).2.2.symm
      simpa [projIcc_of_mem hT t.2] using hp
    rw [hνt_eq]
    exact withDensity_absolutelyContinuous _ _
  have hκR_ac (s : ℝ) : probabilityCurveKernel hT νR s ≪ μ := hνR_ac (projIcc 0 T hT s)
  have hf_raw_m : Measurable f_raw :=
    Probability.measurable_toReal_kernel_rnDeriv_const (probabilityCurveKernel hT νR) μ
  have hf_raw_props (t : Icc 0 T) :
      Integrable (fun z => f_raw (t.1, z)) μ ∧
      (∫ z, f_raw (t.1, z) ∂μ) = 1 ∧
      μ.withDensity (fun z => ENNReal.ofReal (f_raw (t.1, z))) = (νR t : Measure P) := by
    have hp := Probability.kernel_density_integrable_mass_withDensity
      (probabilityCurveKernel hT νR) μ hκR_ac t.1
    rwa [probabilityCurveKernel_of_mem hT νR t.2] at hp
  have hgR_ae (t : Icc 0 T) : gR t =ᵐ[μ] (fun z => f_raw (t.1, z)) := by
    have hnull : ∫⁻ z in (Metric.closedBall (0 : P) R)ᶜ,
        ENNReal.ofReal (f_raw (t.1, z)) ∂μ = 0 := by
      rw [← withDensity_apply _ Metric.isClosed_closedBall.measurableSet.compl,
        (hf_raw_props t).2.2, hνR_ball t]
    have hae_impl : ∀ᵐ z ∂μ, z ∈ (Metric.closedBall (0 : P) R)ᶜ →
        ENNReal.ofReal (f_raw (t.1, z)) = 0 :=
      (setLIntegral_eq_zero_iff Metric.isClosed_closedBall.measurableSet.compl
        ((hf_raw_m.comp measurable_prodMk_left).ennreal_ofReal)).mp hnull
    filter_upwards [hae_impl] with z hz
    change (if z ∈ Metric.closedBall (0 : P) R then f_raw (t.1, z) else 0) = f_raw (t.1, z)
    split_ifs with hm
    · rfl
    · exact (le_antisymm (ENNReal.ofReal_eq_zero.mp (hz hm)) ENNReal.toReal_nonneg).symm
  have hgR_props (t : Icc 0 T) :
      (∀ z, 0 ≤ gR t z) ∧ Integrable (gR t) μ ∧ (∫ z, gR t z ∂μ) = 1 ∧
      (νR t : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (gR t z)) ∧
      ∀ᵐ z ∂μ, gR t z ≤ pR⁻¹ * f (t.1, z) := by
    have h0 : ∀ z, 0 ≤ gR t z := fun z => by
      change 0 ≤ if z ∈ Metric.closedBall (0 : P) R then f_raw (t.1, z) else 0
      split_ifs; exact ENNReal.toReal_nonneg; exact le_rfl
    have hi : Integrable (gR t) μ := (hf_raw_props t).1.congr (hgR_ae t).symm
    have hm : (∫ z, gR t z ∂μ) = 1 :=
      (integral_congr_ae (hgR_ae t)).trans (hf_raw_props t).2.1
    have hwd : (νR t : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (gR t z)) := by
      rw [← (hf_raw_props t).2.2]
      exact withDensity_congr_ae (Eventually.mono (hgR_ae t) fun z hz => by dsimp only; rw [hz])
    have hνt_f : (ν t : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (f (t.1, z))) := by
      simpa [projIcc_of_mem hT t.2] using (hf_props t.1).2.2.symm
    have hle_meas : μ.withDensity (fun z => ENNReal.ofReal (gR t z)) ≤
        μ.withDensity (fun z => ENNReal.ofReal (pR⁻¹ * f (t.1, z))) := by
      rw [← hwd]
      refine (hνR_le t).trans_eq ?_
      have hm_f : Measurable (fun z : P => ENNReal.ofReal (f (t.1, z))) :=
        (hf_m.comp measurable_prodMk_left).ennreal_ofReal
      rw [hνt_f, ← withDensity_smul _ hm_f]
      refine withDensity_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only [Pi.smul_apply, smul_eq_mul]
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hpR_pos.le)]
    have hdom_ae := ae_le_of_withDensity_le μ hi ((hf_props t.1).1.const_mul pR⁻¹)
      (Eventually.of_forall h0)
      (Eventually.of_forall fun z => mul_nonneg (inv_nonneg.mpr hpR_pos.le) (hf0 (t.1, z)))
      hle_meas
    exact ⟨h0, hi, hm, hwd, hdom_ae⟩
  have hqR_props (t : Icc 0 T) :
      (∀ x, 0 ≤ qR t x) ∧ Integrable (qR t) μ_X ∧ (∫ x, qR t x ∂μ_X) = 1 ∧
      (νR t : Measure P).fst = μ_X.withDensity (fun x => ENNReal.ofReal (qR t x)) ∧
      ∀ᵐ x ∂μ_X, qR t x ≤ pR⁻¹ * (∫ v, f (t.1, (x, v)) ∂(stdGaussian V)) := by
    have hg_m : Measurable (gR t) :=
      Measurable.ite Metric.isClosed_closedBall.measurableSet
        (hf_raw_m.comp measurable_prodMk_left) measurable_const
    have hmarg : Integrable (qR t) μ_X ∧ (∀ x, 0 ≤ qR t x) ∧ (∫ x, qR t x ∂μ_X) = 1 ∧
        ((μ_X.prod (stdGaussian V)).withDensity (fun z => ENNReal.ofReal (gR t z))).fst =
          μ_X.withDensity (fun x => ENNReal.ofReal (qR t x)) :=
      density_marginal_properties (μ := μ_X) (κ := stdGaussian V)
        hg_m (hgR_props t).1 (by simpa [hμ_prod] using (hgR_props t).2.2.1)
    rw [← hμ_prod, ← (hgR_props t).2.2.2.1] at hmarg
    have hle_sub : ∀ᵐ x ∂μ_X, qR t x ≤ pR⁻¹ * (∫ v, f (t.1, (x, v)) ∂(stdGaussian V)) := by
      have hdom_prod : ∀ᵐ z ∂(μ_X.prod (stdGaussian V)), gR t z ≤ pR⁻¹ * f (t.1, z) := by
        simpa [hμ_prod] using (hgR_props t).2.2.2.2
      have hfi_prod : Integrable (fun z => f (t.1, z)) (μ_X.prod (stdGaussian V)) := by
        simpa [hμ_prod] using (hf_props t.1).1
      filter_upwards [Measure.ae_ae_of_ae_prod hdom_prod, hfi_prod.prod_right_ae] with x hx_ae hx_int
      have hgi_int : Integrable (fun v => gR t (x, v)) (stdGaussian V) := by
        refine (hx_int.const_mul pR⁻¹).mono'
          ((hg_m.comp measurable_prodMk_left).aestronglyMeasurable) ?_
        filter_upwards [hx_ae] with v hv
        rw [Real.norm_of_nonneg ((hgR_props t).1 (x, v))]
        exact hv
      calc
        qR t x = ∫ v, gR t (x, v) ∂(stdGaussian V) := rfl
        _ ≤ ∫ v, pR⁻¹ * f (t.1, (x, v)) ∂(stdGaussian V) :=
          integral_mono_ae hgi_int (hx_int.const_mul pR⁻¹) hx_ae
        _ = pR⁻¹ * ∫ v, f (t.1, (x, v)) ∂(stdGaussian V) := integral_const_mul _ _
    exact ⟨fun x => integral_nonneg fun v => (hgR_props t).1 (x, v),
      hmarg.1, hmarg.2.2.1, hmarg.2.2.2, hle_sub⟩
  have hg_ext_m : Measurable g_ext :=
    Measurable.ite (Metric.isClosed_closedBall.measurableSet.preimage measurable_snd)
      hf_raw_m measurable_const
  have hρR_m : Measurable ρR := (hw_m.comp measurable_snd).mul hg_ext_m
  have hFR_m : Measurable FR := hρR_m.smul hA
  have hρR_0 (p : Z) : 0 ≤ ρR p := by
    refine mul_nonneg (hw_pos p.2).le ?_
    change 0 ≤ if p.2 ∈ Metric.closedBall (0 : P) R then f_raw p else 0
    split_ifs; exact ENNReal.toReal_nonneg; exact le_rfl
  have hρR_vol (t : Icc 0 T) :
      (νR t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρR (t.1, z))) := by
    rw [(hgR_props t).2.2.2.1, hμ_eq]
    have hg_t_m : Measurable (gR t) :=
      Measurable.ite Metric.isClosed_closedBall.measurableSet
        (hf_raw_m.comp measurable_prodMk_left) measurable_const
    exact withDensity_mul_of_pos volume hw_m (fun z => (hw_pos z).le) hg_t_m
  have hW2_cont (t : Icc 0 T) :
      Tendsto (fun s => wasserstein 2 ((νR s).map (WithLp.toLp 2))
        ((νR t).map (WithLp.toLp 2))) (𝓝 t) (𝓝 0) := by
    let L_lp : P →L[ℝ] Phase := (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.toContinuousLinearMap
    let toLpPath : C(Icc 0 T, P) → C(Icc 0 T, Phase) :=
      ContinuousMap.comp ⟨L_lp, L_lp.continuous⟩
    let Q_lp : ProbabilityMeasure C(Icc 0 T, Phase) :=
      QR.map toLpPath
    have hQ_lp_fin : (∫⁻ γ, ‖γ‖ₑ ^ 2 ∂(Q_lp : Measure C(Icc 0 T, Phase))) ≠ ⊤ := by
      have hcomp_m : Measurable toLpPath :=
        (ContinuousMap.continuous_postcomp ⟨L_lp, L_lp.continuous⟩).measurable
      have he_m : Measurable (fun γ : C(Icc 0 T, Phase) => ‖γ‖ₑ ^ 2) :=
        continuous_eNorm.measurable.pow_const 2
      rw [ProbabilityMeasure.toMeasure_map, lintegral_map he_m hcomp_m]
      have h_ae : (fun γ : C(Icc 0 T, P) =>
          ‖ContinuousMap.comp ⟨L_lp, L_lp.continuous⟩ γ‖ₑ ^ 2) ≤ᵐ[(QR : Measure C(Icc 0 T, P))]
          fun _ => ENNReal.ofReal (R ^ 2) := by
        rw [Filter.EventuallyLE]
        filter_upwards [compl_mem_ae_iff.mpr hQR_ball] with γ hγ
        have hγ' : γ ∈ pathBall d hT R := not_not.mp hγ
        have hnorm_le : ‖ContinuousMap.comp ⟨L_lp, L_lp.continuous⟩ γ‖ ≤ R := by
          rw [ContinuousMap.norm_le _ hR0]
          intro s
          have hs := hγ' s
          change ‖L_lp (γ s)‖ ≤ R
          have heq : ‖L_lp (γ s)‖ ^ 2 = ‖(γ s).1‖ ^ 2 + ‖(γ s).2‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
          nlinarith [norm_nonneg (L_lp (γ s)), heq ▸ hs]
        calc
          ‖ContinuousMap.comp ⟨L_lp, L_lp.continuous⟩ γ‖ₑ ^ 2 ≤ (ENNReal.ofReal R) ^ 2 := by
            refine pow_le_pow_left' ?_ 2
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal hnorm_le
          _ = ENNReal.ofReal (R ^ 2) := (ENNReal.ofReal_pow hR0 2).symm
      refine (lintegral_mono_ae h_ae).trans_lt ?_ |>.ne
      simp [lintegral_const, measure_univ]
    have hmap_eq (s : Icc 0 T) : Q_lp.map (fun γ => γ s) = (νR s).map (WithLp.toLp 2) := by
      ext1
      dsimp only [Q_lp, νR, toLpPath, ContinuousMap.coe_mk]
      have h_toLp_m : Measurable (WithLp.toLp 2 : P → Phase) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous.measurable
      simp only [ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map (ContinuousMap.measurable_eval s)
          (ContinuousMap.continuous_postcomp ⟨L_lp, L_lp.continuous⟩).measurable,
        Measure.map_map h_toLp_m (ContinuousMap.measurable_eval s)]
      rfl
    simpa only [hmap_eq] using tendsto_wasserstein_two_eval_law Q_lp hQ_lp_fin t
  have hocc_le : occupationMeasure hT νR ≤ ENNReal.ofReal pR⁻¹ • occupationMeasure hT ν := by
    rw [occupationMeasure_eq_map_eval hT νR QR (fun _ => rfl),
      occupationMeasure_eq_map_eval hT ν Q hQ_marg]
    have hprod_le : (volume.restrict (Ioo 0 T)).prod (QR : Measure C(Icc 0 T, P)) ≤
        ENNReal.ofReal pR⁻¹ • ((volume.restrict (Ioo 0 T)).prod (Q : Measure C(Icc 0 T, P))) := by
      rw [← Measure.prod_smul_right]
      exact Measure.prod_mono le_rfl hQR_le
    have hΦ_m : Measurable (fun p : ℝ × C(Icc 0 T, P) => (p.1, p.2 (projIcc 0 T hT p.1))) :=
      (continuous_fst.prodMk (continuous_eval.comp
        (continuous_snd.prodMk ((continuous_projIcc (a := 0) (b := T) (h := hT)).comp
          continuous_fst)))).measurable
    rw [← Measure.map_smul _ hΦ_m.aemeasurable]
    exact Measure.map_mono hprod_le hΦ_m
  let τ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hΩ_eq : (volume : Measure Z).restrict Ω = τ.prod volume := by
    change (volume : Measure Z).restrict (Ioo 0 T ×ˢ (univ : Set P)) = _
    rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  have hρ_m : Measurable ρ := by rw [hρ_def]; exact (hw_m.comp measurable_snd).mul hf_m
  have hρ_0 (p : Z) : 0 ≤ ρ p := by rw [hρ_def]; exact mul_nonneg (hw_pos p.2).le (hf0 p)
  have hρ_vol (t : Icc 0 T) :
      (ν t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ (t.1, z))) := by
    have hνt_f : (ν t : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (f (t.1, z))) := by
      simpa [projIcc_of_mem hT t.2] using (hf_props t.1).2.2.symm
    rw [hνt_f, hμ_eq, hρ_def]
    exact withDensity_mul_of_pos volume hw_m (fun z => (hw_pos z).le) (hf_m.comp measurable_prodMk_left)
  have hocc_orig_wd : occupationMeasure hT ν =
      (τ.prod volume).withDensity (fun p => ENNReal.ofReal (ρ p)) :=
    occupationMeasure_eq_withDensity_prod_of_aemeasurable hT ν volume hρ_m.aemeasurable hρ_vol
  have hocc_R_wd : occupationMeasure hT νR =
      (τ.prod volume).withDensity (fun p => ENNReal.ofReal (ρR p)) :=
    occupationMeasure_eq_withDensity_prod_of_aemeasurable hT νR volume hρR_m.aemeasurable hρR_vol
  have hPDE_R : HasWeakDivergenceZero Ω volume
      (fun p => (ρR p, (ρR p • p.2.2, -(ρR p • gradient U p.2.1) + FR p))) := by
    let V_drift : Z → P := fun p => (p.2.2, -gradient U p.2.1 + A p)
    have hloc_orig : LocallyIntegrableOn (fun p => ((1 : ℝ), V_drift p)) Ω (occupationMeasure hT ν) := by
      rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
      intro k hkΩ hk
      have hJk : IntegrableOn J k volume := hweak_loc.integrableOn_compact_subset hkΩ hk
      have hFA_k : J =ᵐ[volume.restrict k] fun p => ρ p • ((1 : ℝ), V_drift p) := by
        have hsub_meas : volume.restrict k ≤ volume.restrict Ω := Measure.restrict_mono hkΩ le_rfl
        have hFA' : ∀ᵐ p ∂volume.restrict Ω, F p = ρ p • A p := by rwa [hΩ_eq]
        filter_upwards [ae_mono hsub_meas hFA'] with p hp
        rw [hJ_def]
        dsimp only [V_drift]
        rw [Prod.smul_mk, smul_eq_mul, mul_one, Prod.smul_mk, smul_add, smul_neg, hp, neg_smul]
      have hsmul_k : Integrable (fun p => ρ p • ((1 : ℝ), V_drift p)) (volume.restrict k) :=
        hJk.congr hFA_k
      have hwd_k : (occupationMeasure hT ν).restrict k =
          (volume.restrict k).withDensity (fun p => ENNReal.ofReal (ρ p)) := by
        rw [hocc_orig_wd, restrict_withDensity hk.measurableSet, ← hΩ_eq,
          Measure.restrict_restrict_of_subset hkΩ]
      rw [IntegrableOn, hwd_k, integrable_withDensity_iff_integrable_smul₀'
        hρ_m.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine hsmul_k.congr (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hρ_0 p)]
    have hloc_R : LocallyIntegrableOn (fun p => ((1 : ℝ), V_drift p)) Ω (occupationMeasure hT νR) := by
      rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
      intro k hkΩ hk
      have h1 : IntegrableOn (fun p => ((1 : ℝ), V_drift p)) k
          (ENNReal.ofReal pR⁻¹ • occupationMeasure hT ν) := by
        rw [IntegrableOn, Measure.restrict_smul]
        exact (hloc_orig.integrableOn_compact_subset hkΩ hk).smul_measure ENNReal.ofReal_lt_top.ne
      exact h1.mono_measure hocc_le
    have hchar_R : ∀ᵐ γ ∂(QR : Measure C(Icc 0 T, P)),
        AbsolutelyContinuousOnInterval (fun t => γ (projIcc 0 T hT t)) 0 T ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt (fun s => γ (projIcc 0 T hT s)) (V_drift (t, γ (projIcc 0 T hT t))) t :=
      Measure.absolutelyContinuous_of_le_smul hQR_le hQ_char
    have hweak_R : HasWeakContinuityEquation Ω (occupationMeasure hT νR) V_drift :=
      hasWeakContinuityEquation_of_ae_characteristics hT νR QR (fun _ => rfl) hloc_R hchar_R
    have h_eq : ((volume : Measure Z).withDensity (fun p => ENNReal.ofReal (ρR p))).restrict Ω =
        occupationMeasure hT νR := by
      rw [hocc_R_wd, restrict_withDensity Ω.isOpen.measurableSet, hΩ_eq]
    have hocc_R_restrict : (occupationMeasure hT νR).restrict Ω = occupationMeasure hT νR := by
      rw [← h_eq, Measure.restrict_restrict_of_subset Subset.rfl]
    have hloc_wd : LocallyIntegrableOn (fun p => ((1 : ℝ), V_drift p)) Ω
        ((volume : Measure Z).withDensity (fun p => ENNReal.ofReal (ρR p))) := by
      rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
      intro k hkΩ hk
      change Integrable (fun p => ((1 : ℝ), V_drift p))
        (((volume : Measure Z).withDensity (fun p => ENNReal.ofReal (ρR p))).restrict k)
      rw [← Measure.restrict_restrict_of_subset
        (μ := (volume : Measure Z).withDensity (fun p => ENNReal.ofReal (ρR p))) hkΩ, h_eq]
      exact hweak_R.1.integrableOn_compact_subset hkΩ hk
    have hwd_R : HasWeakContinuityEquation Ω
        ((volume : Measure Z).withDensity (fun p => ENNReal.ofReal (ρR p))) V_drift := by
      refine ⟨hloc_wd, fun φ => ?_⟩
      have heq_int : (∫ z in Ω, fderiv ℝ φ z ((1 : ℝ), V_drift z)
          ∂(volume : Measure Z).withDensity (fun p => ENNReal.ofReal (ρR p))) =
          ∫ z in Ω, fderiv ℝ φ z ((1 : ℝ), V_drift z) ∂occupationMeasure hT νR := by
        rw [h_eq, hocc_R_restrict]
      rw [heq_int]
      exact hweak_R.2 φ
    have hdiv := (hasWeakContinuityEquation_withDensity_ofReal_iff (Ω := Ω)
      (μ := (volume : Measure Z)) hρR_m.aemeasurable
      (Eventually.of_forall hρR_0)).mp hwd_R
    refine hdiv.congr_ae (Eventually.of_forall fun p => ?_)
    simp only [V_drift, FR, Prod.smul_mk, smul_add, smul_neg]
  have hact_R_eq : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p)) =
      ((Q : Measure C(Icc 0 T, P)) (pathBall d hT R))⁻¹ *
        ∫⁻ t in Ioo 0 T, ∫⁻ γ in pathBall d hT R,
          ENNReal.ofReal (‖A (t, γ (projIcc 0 T hT t))‖ ^ 2) ∂(Q : Measure C(Icc 0 T, P)) := by
    have hpw_eq (p : Z) : (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p) =
        ENNReal.ofReal (ρR p) * ENNReal.ofReal (‖A p‖ ^ 2) :=
      action_ratio_smul_eq (hρR_0 p) (A p)
    simp_rw [hpw_eq]
    have hwd_int : (∫⁻ p in Ω, ENNReal.ofReal (ρR p) * ENNReal.ofReal (‖A p‖ ^ 2)) =
        ∫⁻ p, ENNReal.ofReal (‖A p‖ ^ 2) ∂((τ.prod volume).withDensity (fun p => ENNReal.ofReal (ρR p))) := by
      have h1 := lintegral_withDensity_eq_lintegral_mul (τ.prod volume)
        hρR_m.ennreal_ofReal ((hA.norm.pow_const 2).ennreal_ofReal)
      dsimp only [Pi.mul_apply] at h1
      rw [hΩ_eq, h1]
    change (∫⁻ p in Ω, ENNReal.ofReal (ρR p) * ENNReal.ofReal (‖A p‖ ^ 2)) = _
    rw [hwd_int, ← hocc_R_wd, occupationMeasure_eq_map_eval hT νR QR (fun _ => rfl)]
    let Φ : ℝ × C(Icc 0 T, P) → Z := fun p => (p.1, p.2 (projIcc 0 T hT p.1))
    have hΦ_m : Measurable Φ :=
      (continuous_fst.prodMk (continuous_eval.comp
        (continuous_snd.prodMk ((continuous_projIcc (a := 0) (b := T) (h := hT)).comp
          continuous_fst)))).measurable
    have hmeas_in : Measurable (fun p : ℝ × C(Icc 0 T, P) => ENNReal.ofReal (‖A (Φ p)‖ ^ 2)) :=
      ((hA.norm.pow_const 2).ennreal_ofReal).comp hΦ_m
    rw [lintegral_map ((hA.norm.pow_const 2).ennreal_ofReal) hΦ_m,
      lintegral_prod _ hmeas_in.aemeasurable]
    have h_inner (t : ℝ) :
        (∫⁻ γ, ENNReal.ofReal (‖A (Φ (t, γ))‖ ^ 2) ∂(QR : Measure C(Icc 0 T, P))) =
        ((Q : Measure C(Icc 0 T, P)) (pathBall d hT R))⁻¹ *
          ∫⁻ γ in pathBall d hT R, ENNReal.ofReal (‖A (Φ (t, γ))‖ ^ 2)
            ∂(Q : Measure C(Icc 0 T, P)) := by
      change (∫⁻ γ, ENNReal.ofReal (‖A (Φ (t, γ))‖ ^ 2) ∂(condPathProb hT Q R hne : Measure _)) = _
      rw [condPathProb_eq_smul_restrict, lintegral_smul_measure]
      change ENNReal.ofReal pR⁻¹ * _ = _
      rw [ENNReal.ofReal_inv_of_pos hpR_pos, ENNReal.ofReal_toReal hpR_lt]
    simp_rw [h_inner]
    have hmeas_t : Measurable (fun t : ℝ =>
        ∫⁻ γ in pathBall d hT R, ENNReal.ofReal (‖A (Φ (t, γ))‖ ^ 2)
          ∂(Q : Measure C(Icc 0 T, P))) := by
      have hind_m : Measurable (fun p : ℝ × C(Icc 0 T, P) =>
          (pathBall d hT R).indicator (fun γ' => ENNReal.ofReal (‖A (Φ (p.1, γ'))‖ ^ 2)) p.2) := by
        have heq : (fun p : ℝ × C(Icc 0 T, P) =>
            (pathBall d hT R).indicator (fun γ' => ENNReal.ofReal (‖A (Φ (p.1, γ'))‖ ^ 2)) p.2) =
            (univ ×ˢ pathBall d hT R).indicator (fun p => ENNReal.ofReal (‖A (Φ p)‖ ^ 2)) := by
          ext ⟨t, γ⟩; by_cases hγ : γ ∈ pathBall d hT R <;> simp [hγ]
        rw [heq]
        exact hmeas_in.indicator (MeasurableSet.univ.prod (measurableSet_pathBall d hT R))
      have h_rw (t : ℝ) : (∫⁻ γ in pathBall d hT R, ENNReal.ofReal (‖A (Φ (t, γ))‖ ^ 2)
          ∂(Q : Measure C(Icc 0 T, P))) =
          ∫⁻ γ, (pathBall d hT R).indicator (fun γ' => ENNReal.ofReal (‖A (Φ (t, γ'))‖ ^ 2)) γ
            ∂(Q : Measure C(Icc 0 T, P)) :=
        (lintegral_indicator (measurableSet_pathBall d hT R) _).symm
      simp_rw [h_rw]
      exact hind_m.lintegral_prod_right'
    rw [lintegral_const_mul _ hmeas_t]
  have hact_R_fin : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p)) < ⊤ := by
    rw [hact_R_eq]
    have hinv_lt : ((Q : Measure C(Icc 0 T, P)) (pathBall d hT R))⁻¹ ≠ ⊤ := by
      rw [← ENNReal.ofReal_toReal hpR_lt, ← ENNReal.ofReal_inv_of_pos hpR_pos]
      exact ENNReal.ofReal_ne_top
    refine ENNReal.mul_lt_top hinv_lt.lt_top ?_
    have hle_all : (∫⁻ t in Ioo 0 T, ∫⁻ γ in pathBall d hT R,
        ENNReal.ofReal (‖A (t, γ (projIcc 0 T hT t))‖ ^ 2) ∂(Q : Measure C(Icc 0 T, P))) ≤
        ∫⁻ p, ENNReal.ofReal (‖A p‖ ^ 2) ∂occupationMeasure hT ν := by
      rw [occupationMeasure_eq_map_eval hT ν Q hQ_marg]
      let Φ : ℝ × C(Icc 0 T, P) → Z := fun p => (p.1, p.2 (projIcc 0 T hT p.1))
      have hΦ_m : Measurable Φ :=
        (continuous_fst.prodMk (continuous_eval.comp
          (continuous_snd.prodMk ((continuous_projIcc (a := 0) (b := T) (h := hT)).comp
            continuous_fst)))).measurable
      have hlp : (∫⁻ p : ℝ × C(Icc 0 T, P), ENNReal.ofReal (‖A (Φ p)‖ ^ 2)
            ∂((volume.restrict (Ioo 0 T)).prod (Q : Measure C(Icc 0 T, P)))) =
          ∫⁻ t, ∫⁻ γ, ENNReal.ofReal (‖A (Φ (t, γ))‖ ^ 2) ∂(Q : Measure C(Icc 0 T, P))
            ∂(volume.restrict (Ioo 0 T)) :=
        lintegral_prod _ (((hA.norm.pow_const 2).ennreal_ofReal).comp hΦ_m).aemeasurable
      rw [lintegral_map ((hA.norm.pow_const 2).ennreal_ofReal) hΦ_m, hlp]
      exact setLIntegral_mono' measurableSet_Ioo fun _ _ => setLIntegral_le_lintegral _ _
    exact hle_all.trans_lt hact_orig_fin
  have hent_R (t : Icc 0 T) :
      klDiv (νR t : Measure P) μ ≠ ⊤ ∧
      (klDiv (νR t : Measure P) μ).toReal ≤ M_ent ∧
      klDiv ((νR t : Measure P).fst) μ_X ≠ ⊤ ∧
      (klDiv ((νR t : Measure P).fst) μ_X).toReal ≤ M_ent := by
    have hgR_m : Measurable (gR t) :=
      Measurable.ite Metric.isClosed_closedBall.measurableSet
        (hf_raw_m.comp measurable_prodMk_left) measurable_const
    have hf_m_t : Measurable (fun z => f (t.1, z)) := hf_m.comp measurable_prodMk_left
    have hνt_f : (ν t : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (f (t.1, z))) := by
      simpa [projIcc_of_mem hT t.2] using (hf_props t.1).2.2.symm
    have hfin_orig_t : klDiv (μ.withDensity (fun z => ENNReal.ofReal (f (t.1, z)))) μ ≠ ⊤ := by
      rw [← hνt_f]; exact (hM0 t).1
    have hf_log_pos := integrable_mul_log_pos_of_klDiv_ne_top hf_m_t.aemeasurable
      (Eventually.of_forall fun z => hf0 (t.1, z)) (hf_props t.1).2.1 hfin_orig_t
    have hpR_inv_le : pR⁻¹ ≤ 2 := by
      nlinarith [inv_mul_cancel₀ hpR_pos.ne']
    have hpw_dom : ∀ᵐ z ∂μ, klFun (gR t z) ≤
        2 * (f (t.1, z) * max (Real.log (f (t.1, z))) 0) + (2 * Real.log 2) * f (t.1, z) + 1 := by
      filter_upwards [(hgR_props t).2.2.2.2] with z hz
      have hz2 : gR t z ≤ 2 * f (t.1, z) := hz.trans (mul_le_mul_of_nonneg_right hpR_inv_le (hf0 _))
      exact (klFun_le_of_le_mul (by norm_num) (hf0 _) ((hgR_props t).1 z) hz2).trans_eq (by ring)
    have hbound_int : Integrable (fun z =>
        2 * (f (t.1, z) * max (Real.log (f (t.1, z))) 0) + (2 * Real.log 2) * f (t.1, z) + 1) μ :=
      ((hf_log_pos.const_mul 2).add ((hf_props t.1).1.const_mul (2 * Real.log 2))).add
        (integrable_const 1)
    have hklR_int : Integrable (fun z => klFun (gR t z)) μ :=
      hbound_int.mono_nonneg
        ((continuous_klFun.measurable.comp hgR_m).aestronglyMeasurable)
        (Eventually.of_forall fun z => klFun_nonneg ((hgR_props t).1 z))
        hpw_dom
    have hklR_eq : klDiv (νR t : Measure P) μ =
        ENNReal.ofReal (∫ z, klFun (gR t z) ∂μ) := by
      rw [(hgR_props t).2.2.2.1,
        klDiv_withDensity_ofReal_eq_lintegral_klFun hgR_m.aemeasurable
          (Eventually.of_forall (hgR_props t).1) (hgR_props t).2.2.1,
        ← ofReal_integral_eq_lintegral_ofReal hklR_int
          (Eventually.of_forall fun z => klFun_nonneg ((hgR_props t).1 z))]
    have hklR_ne_top : klDiv (νR t : Measure P) μ ≠ ⊤ := by
      rw [hklR_eq]; exact ENNReal.ofReal_ne_top
    have hkl_orig_int : Integrable (fun z => klFun (f (t.1, z))) μ := by
      have h1 : Integrable (fun z => f (t.1, z) * Real.log (f (t.1, z))) μ :=
        (klDiv_withDensity_ofReal_ne_top_iff_integrable hf_m_t.aemeasurable
          (Eventually.of_forall fun z => hf0 (t.1, z)) (hf_props t.1).2.1).mp hfin_orig_t
      exact ((h1.add (integrable_const 1)).sub (hf_props t.1).1).congr
        (Eventually.of_forall fun z => by simp [klFun_apply])
    have hkl_orig_toReal : (klDiv (ν t : Measure P) μ).toReal = ∫ z, klFun (f (t.1, z)) ∂μ := by
      rw [hνt_f, klDiv_withDensity_ofReal_eq_lintegral_klFun hf_m_t.aemeasurable
        (Eventually.of_forall fun z => hf0 (t.1, z)) (hf_props t.1).2.1,
        ← ofReal_integral_eq_lintegral_ofReal hkl_orig_int
          (Eventually.of_forall fun z => klFun_nonneg (hf0 (t.1, z))),
        ENNReal.toReal_ofReal (integral_nonneg fun z => klFun_nonneg (hf0 (t.1, z)))]
    have hklR_le : (klDiv (νR t : Measure P) μ).toReal ≤ M_ent := by
      rw [hklR_eq, ENNReal.toReal_ofReal (integral_nonneg fun z => klFun_nonneg ((hgR_props t).1 z))]
      have h2 : ∫ z, klFun (gR t z) ∂μ ≤
          ∫ z, 2 * (f (t.1, z) * max (Real.log (f (t.1, z))) 0) + (2 * Real.log 2) * f (t.1, z) + 1 ∂μ :=
        integral_mono_ae hklR_int hbound_int hpw_dom
      have h3 : ∫ z, f (t.1, z) * max (Real.log (f (t.1, z))) 0 ∂μ ≤
          (klDiv (ν t : Measure P) μ).toReal + 1 + Real.exp (-1) := by
        have hc1 : (∫ z, f (t.1, z) + Real.exp (-1) ∂μ) = 1 + Real.exp (-1) := by
          rw [integral_add (hf_props t.1).1 (integrable_const _), (hf_props t.1).2.1, integral_const]
          simp
        have hadd_i : Integrable (fun z => klFun (f (t.1, z)) + (f (t.1, z) + Real.exp (-1))) μ :=
          hkl_orig_int.add ((hf_props t.1).1.add (integrable_const _))
        have hsum_eq : ∫ z, klFun (f (t.1, z)) + (f (t.1, z) + Real.exp (-1)) ∂μ =
            (klDiv (ν t : Measure P) μ).toReal + 1 + Real.exp (-1) := by
          have hia := integral_add hkl_orig_int ((hf_props t.1).1.add (integrable_const (Real.exp (-1))))
          dsimp only [Pi.add_apply] at hia
          rw [hia, hkl_orig_toReal, hc1]
          ring
        rw [← hsum_eq]
        exact integral_mono hf_log_pos hadd_i fun z => by linarith [mul_max_log_zero_le (hf0 (t.1, z))]
      have h4 : (∫ z, 2 * (f (t.1, z) * max (Real.log (f (t.1, z))) 0) +
          (2 * Real.log 2) * f (t.1, z) + 1 ∂μ) =
          2 * (∫ z, f (t.1, z) * max (Real.log (f (t.1, z))) 0 ∂μ) +
            (2 * Real.log 2) * (∫ z, f (t.1, z) ∂μ) + 1 := by
        have hia1 := integral_add ((hf_log_pos.const_mul 2).add ((hf_props t.1).1.const_mul (2 * Real.log 2)))
          (integrable_const (1 : ℝ))
        have hia2 := integral_add (hf_log_pos.const_mul 2) ((hf_props t.1).1.const_mul (2 * Real.log 2))
        dsimp only [Pi.add_apply] at hia1 hia2
        rw [hia1, hia2, integral_const_mul, integral_const_mul, integral_const]
        simp
      rw [h4, (hf_props t.1).2.1, mul_one] at h2
      linarith [(hM0 t).2]
    have hmarg_le : klDiv ((νR t : Measure P).fst) μ_X ≤ klDiv (νR t : Measure P) μ := by
      rw [hμ_prod]
      simpa [Measure.fst] using
        (klDiv_marginal_and_conditional_le (ν := (νR t : Measure P))
          (μ := μ_X) (κ := stdGaussian V)).1
    have hmarg_ne_top : klDiv ((νR t : Measure P).fst) μ_X ≠ ⊤ :=
      (hmarg_le.trans_lt hklR_ne_top.lt_top).ne
    have hmarg_toReal : (klDiv ((νR t : Measure P).fst) μ_X).toReal ≤ M_ent :=
      (ENNReal.toReal_mono hklR_ne_top hmarg_le).trans hklR_le
    exact ⟨hklR_ne_top, hklR_le, hmarg_ne_top, hmarg_toReal⟩
  exact ⟨hpR_half, hpR_one, hνR_le, hνR_ball, hgR_props, hqR_props,
    ⟨hρR_m, hFR_m, hρR_0, fun p hp0 => by simp [FR, hp0],
      fun p hpnot => ⟨by change w p.2 * (if p.2 ∈ Metric.closedBall (0 : P) R then f_raw p else 0) = 0; simp [hpnot],
        by change (w p.2 * (if p.2 ∈ Metric.closedBall (0 : P) R then f_raw p else 0)) • A p = 0; simp [hpnot]⟩,
      hρR_vol⟩,
    hW2_cont, hPDE_R, hact_R_fin, hent_R, hact_R_eq⟩

private theorem tendsto_l1_abs_sub_of_pw (T M : ℝ)
    (F_k : ℕ → ℝ → ℝ) (F₀ : ℝ → ℝ)
    (hFm : ∀ k, Measurable (F_k k)) (hF₀m : Measurable F₀)
    (hbnd : ∀ k t, |F_k k t - F₀ t| ≤ M)
    (hpw : ∀ t, Tendsto (fun k => F_k k t) atTop (𝓝 (F₀ t))) :
    Tendsto (fun k => ∫ t in Ioo 0 T, |F_k k t - F₀ t|) atTop (𝓝 0) := by
  let τ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hτ_fin : IsFiniteMeasure τ := ⟨by simp [τ, Real.volume_Ioo]⟩
  conv_rhs => rw [← MeasureTheory.integral_zero (μ := τ) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun k => (continuous_abs.measurable.comp ((hFm k).sub hF₀m)).aestronglyMeasurable)
    (integrable_const M) (fun k => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
  · rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact hbnd k t
  · have h1 : Tendsto (fun k => |F_k k t - F₀ t|) atTop (𝓝 |F₀ t - F₀ t|) :=
      ((hpw t).sub tendsto_const_nhds).abs
    rwa [sub_self, abs_zero] at h1

open Classical in
private theorem restricted_weighted_L1_and_W2
    (T : ℝ) (hT : 0 ≤ T)
    (ν : C(Icc 0 T, ProbabilityMeasure P)) (Q : ProbabilityMeasure C(Icc 0 T, P))
    (hQ_marg : ∀ t : Icc 0 T, Q.map (fun γ => γ t) = ν t)
    (hQ_sup_fin : (∫⁻ γ, ⨆ t : Icc 0 T, ENNReal.ofReal (‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2)
      ∂(Q : Measure C(Icc 0 T, P))) < ⊤)
    (ρ : Z → ℝ) (hρ_m : Measurable ρ) (hρ_0 : ∀ p, 0 ≤ ρ p)
    (hρ_vol : ∀ t : Icc 0 T, (ν t : Measure P) =
      volume.withDensity (fun z => ENNReal.ofReal (ρ (t.1, z))))
    (R₀ : ℝ) (hhalf : ∀ R, R₀ ≤ R → (1 / 2 : ℝ≥0∞) < (Q : Measure _) (pathBall d hT R))
    (hne : ∀ R, R₀ ≤ R → (Q : Measure _) (pathBall d hT R) ≠ 0)
    (νR : ℝ → C(Icc 0 T, ProbabilityMeasure P)) (ρR : ℝ → Z → ℝ)
    (hQR_eval : ∀ R (hR : R₀ ≤ R) (t : Icc 0 T), (νR R t : Measure P) =
      ((condPathProb hT Q R (hne R hR)).map (fun γ => γ t) : Measure P))
    (hρR_m : ∀ R, R₀ ≤ R → Measurable (ρR R))
    (hρR_0 : ∀ R, R₀ ≤ R → ∀ p, 0 ≤ ρR R p)
    (hνR_ball : ∀ R, R₀ ≤ R → ∀ t : Icc 0 T,
      (νR R t : Measure P) (Metric.closedBall (0 : P) R)ᶜ = 0)
    (hρR_vol : ∀ R, R₀ ≤ R → ∀ t : Icc 0 T, (νR R t : Measure P) =
      volume.withDensity (fun z => ENNReal.ofReal (ρR R (t.1, z)))) :
    (∀ R, R₀ ≤ R → ∀ t : Icc 0 T,
      Integrable (fun z => (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * |ρR R (t.1, z) - ρ (t.1, z)|) volume) ∧
    (∀ ε > 0, ∀ᶠ R in atTop, ∀ t : Icc 0 T,
      ∫ z, (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * |ρR R (t.1, z) - ρ (t.1, z)| ≤ ε) ∧
    (∀ ε > 0, ∀ᶠ R in atTop, ∀ t : Icc 0 T,
      wasserstein 2 ((νR R t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2)) ≤
        ENNReal.ofReal ε) := by
  have htend_ball := tendsto_measure_pathBall hT Q
  let pR : ℝ → ℝ := fun R => ((Q : Measure C(Icc 0 T, P)) (pathBall d hT R)).toReal
  have htend_pR : Tendsto pR atTop (𝓝 1) := by
    have h1 : Tendsto (fun R => ((Q : Measure C(Icc 0 T, P)) (pathBall d hT R)).toReal) atTop
        (𝓝 (1 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal (by simp)).tendsto.comp htend_ball
    simpa only [ENNReal.toReal_one] using h1
  have htend_pR_inv : Tendsto (fun R => (pR R)⁻¹ - 1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R => (pR R)⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
      (tendsto_inv₀ one_ne_zero).comp htend_pR
    simpa only [inv_one, sub_self] using h1.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hpR_bounds (R : ℝ) (hR : R₀ ≤ R) : (1 / 2 : ℝ) ≤ pR R ∧ pR R ≤ 1 := by
    have hpR_lt : (Q : Measure C(Icc 0 T, P)) (pathBall d hT R) ≠ ⊤ := measure_ne_top _ _
    have h1 : (1 / 2 : ℝ) ≤ pR R := by
      simpa [pR] using ENNReal.toReal_mono hpR_lt (hhalf R hR).le
    have h1_prob : (Q : Measure C(Icc 0 T, P)) (pathBall d hT R) ≤ 1 := prob_le_one
    have h2 : pR R ≤ 1 := by
      simpa [pR] using ENNReal.toReal_mono (by simp) h1_prob
    exact ⟨h1, h2⟩
  let L_lp : P →L[ℝ] Phase := (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.toContinuousLinearMap
  let Ψ : C(Icc 0 T, P) → ℝ := fun γ =>
    1 + ‖ContinuousMap.comp ⟨L_lp, L_lp.continuous⟩ γ‖ ^ 2
  have hΨ_cont : Continuous Ψ :=
    continuous_const.add ((ContinuousMap.continuous_postcomp ⟨L_lp, L_lp.continuous⟩).norm.pow 2)
  have hΨ_nn (γ : C(Icc 0 T, P)) : 0 ≤ Ψ γ := by dsimp [Ψ]; positivity
  have hΨ_dom (γ : C(Icc 0 T, P)) (t : Icc 0 T) :
      1 + ‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2 ≤ Ψ γ := by
    dsimp [Ψ]
    have heq : ‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2 = ‖L_lp (γ t)‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
    have hle : ‖L_lp (γ t)‖ ^ 2 ≤ ‖ContinuousMap.comp ⟨L_lp, L_lp.continuous⟩ γ‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        ((ContinuousMap.comp ⟨L_lp, L_lp.continuous⟩ γ).norm_coe_le_norm t) 2
    linarith
  have hΨ_int : Integrable Ψ (Q : Measure C(Icc 0 T, P)) := by
    refine ⟨hΨ_cont.aestronglyMeasurable, ?_⟩
    change (∫⁻ γ, ‖Ψ γ‖ₑ ∂(Q : Measure C(Icc 0 T, P))) < ⊤
    have hle_sup : (∫⁻ γ, ENNReal.ofReal (Ψ γ) ∂(Q : Measure C(Icc 0 T, P))) ≤
        1 + ∫⁻ γ, ⨆ t : Icc 0 T, ENNReal.ofReal (‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2)
          ∂(Q : Measure C(Icc 0 T, P)) := by
      have hpw (γ : C(Icc 0 T, P)) : ENNReal.ofReal (Ψ γ) =
          1 + ⨆ t : Icc 0 T, ENNReal.ofReal (‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2) := by
        rw [pathBall_comp_eq_norm_sq hT γ, ENNReal.ofReal_add zero_le_one (sq_nonneg _),
          ENNReal.ofReal_one]
      simp_rw [hpw]
      rw [lintegral_add_left measurable_const]
      simp [measure_univ]
    have heq_norm : (∫⁻ γ, ‖Ψ γ‖ₑ ∂(Q : Measure C(Icc 0 T, P))) =
        ∫⁻ γ, ENNReal.ofReal (Ψ γ) ∂(Q : Measure C(Icc 0 T, P)) := by
      refine lintegral_congr_ae (Eventually.of_forall fun γ => ?_)
      dsimp only
      rw [← ofReal_norm, Real.norm_of_nonneg (hΨ_nn γ)]
    rw [heq_norm]
    exact hle_sup.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hQ_sup_fin⟩)
  have htend_tail_Ψ : Tendsto (fun R : ℝ =>
      ∫ γ in (pathBall d hT R)ᶜ, Ψ γ ∂(Q : Measure C(Icc 0 T, P))) atTop (𝓝 0) := by
    apply tendsto_of_seq_tendsto
    intro ns hns
    have h_ind_eq (n : ℕ) : (∫ γ in (pathBall d hT (ns n))ᶜ, Ψ γ ∂(Q : Measure C(Icc 0 T, P))) =
        ∫ γ, (pathBall d hT (ns n))ᶜ.indicator Ψ γ ∂(Q : Measure C(Icc 0 T, P)) :=
      (integral_indicator (measurableSet_pathBall d hT (ns n)).compl).symm
    dsimp only [Function.comp_def]
    simp_rw [h_ind_eq]
    conv_rhs => rw [← MeasureTheory.integral_zero (μ := (Q : Measure C(Icc 0 T, P))) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence Ψ
      (fun n => (hΨ_cont.measurable.indicator
        (measurableSet_pathBall d hT (ns n)).compl).aestronglyMeasurable)
      hΨ_int ?_ (Eventually.of_forall fun γ => ?_)
    · intro n; filter_upwards with γ
      by_cases h : γ ∈ (pathBall d hT (ns n))ᶜ <;> simp [h, hΨ_nn γ, abs_of_nonneg (hΨ_nn γ)]
    · have hcont : Continuous (fun t : Icc 0 T => ‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2) :=
        ((continuous_fst.comp γ.continuous).norm.pow 2).add
          ((continuous_snd.comp γ.continuous).norm.pow 2)
      obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hcont.continuousOn
      obtain ⟨N, hN⟩ := exists_nat_ge (max B 1)
      have hmemN : γ ∈ pathBall d hT (N : ℝ) := fun t => by
        have ht1 : ‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2 ≤ B := hB ⟨t, mem_univ t, rfl⟩
        have h1N : (1 : ℝ) ≤ N := (le_max_right B 1).trans hN
        have hBN : B ≤ (N : ℝ) := (le_max_left B 1).trans hN
        nlinarith
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_atTop.mp hns) N] with n hn
      have hsub : pathBall d hT (N : ℝ) ⊆ pathBall d hT (ns n) :=
        pathBall_mono d hT (Nat.cast_nonneg N) hn
      rw [indicator_of_notMem (not_not.mpr (hsub hmemN))]
  have hwt_L1_int (R : ℝ) (hR : R₀ ≤ R) (t : Icc 0 T) :
      Integrable (fun z => (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * |ρR R (t.1, z) - ρ (t.1, z)|) volume := by
    have hρR_m' := hρR_m R hR
    have hρR_0' := hρR_0 R hR
    have hρR_vol' := hρR_vol R hR t
    have hνR_ball' := hνR_ball R hR t
    have hm : Measurable (fun z : P =>
        (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * |ρR R (t.1, z) - ρ (t.1, z)|) :=
      ((measurable_const.add ((continuous_fst.norm.pow 2).measurable)).add
        ((continuous_snd.norm.pow 2).measurable)).mul
        (continuous_abs.measurable.comp
          ((hρR_m'.comp measurable_prodMk_left).sub (hρ_m.comp measurable_prodMk_left)))
    refine integrable_of_lintegral_ofReal_lt_top hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => by positivity) ?_
    have htri (z : P) : ENNReal.ofReal ((1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * |ρR R (t.1, z) - ρ (t.1, z)|) ≤
        ENNReal.ofReal ((1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * ρR R (t.1, z)) +
          ENNReal.ofReal ((1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * ρ (t.1, z)) := by
      calc
        _ ≤ ENNReal.ofReal ((1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * (ρR R (t.1, z) + ρ (t.1, z))) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
          calc |ρR R (t.1, z) - ρ (t.1, z)| ≤ |ρR R (t.1, z)| + |ρ (t.1, z)| := abs_sub _ _
            _ = ρR R (t.1, z) + ρ (t.1, z) := by
              rw [abs_of_nonneg (hρR_0' (t.1, z)), abs_of_nonneg (hρ_0 (t.1, z))]
        _ = _ := by
          rw [mul_add, ENNReal.ofReal_add (mul_nonneg (by positivity) (hρR_0' _))
            (mul_nonneg (by positivity) (hρ_0 _))]
    refine (lintegral_mono htri).trans_lt ?_
    rw [lintegral_add_left]
    swap
    · exact (((measurable_const.add ((continuous_fst.norm.pow 2).measurable)).add
        ((continuous_snd.norm.pow 2).measurable)).mul
        (hρR_m'.comp measurable_prodMk_left)).ennreal_ofReal
    have hmW : Measurable (fun z : P => ENNReal.ofReal (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) :=
      ((measurable_const.add ((continuous_fst.norm.pow 2).measurable)).add
        ((continuous_snd.norm.pow 2).measurable)).ennreal_ofReal
    have h1 : (∫⁻ z, ENNReal.ofReal ((1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * ρR R (t.1, z))) < ⊤ := by
      have hm' : Measurable (fun z : P => ENNReal.ofReal (ρR R (t.1, z))) :=
        (hρR_m'.comp measurable_prodMk_left).ennreal_ofReal
      have hmW' : Measurable (fun z : P => ENNReal.ofReal (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := hmW
      have hpw' (z : P) : ENNReal.ofReal ((1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * ρR R (t.1, z)) =
          ENNReal.ofReal (ρR R (t.1, z)) * ENNReal.ofReal (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
        rw [mul_comm, ENNReal.ofReal_mul' (by positivity)]
      simp_rw [hpw']
      have hwd' := lintegral_withDensity_eq_lintegral_mul volume hm' hmW'
      dsimp only [Pi.mul_apply] at hwd'
      rw [← hwd', ← hρR_vol']
      calc
        _ ≤ ∫⁻ _z, ENNReal.ofReal (1 + 2 * R ^ 2) ∂(νR R t : Measure P) := by
          refine lintegral_mono_ae ?_
          filter_upwards [compl_mem_ae_iff.mpr hνR_ball'] with z hz
          have hzb := not_not.mp hz
          rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hzb
          have hz1 : ‖z.1‖ ≤ R := (le_max_left _ _).trans hzb
          have hz2 : ‖z.2‖ ≤ R := (le_max_right _ _).trans hzb
          exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg z.1, norm_nonneg z.2])
        _ < ⊤ := by simp [lintegral_const, measure_univ]
    have h2 : (∫⁻ z, ENNReal.ofReal ((1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * ρ (t.1, z))) < ⊤ := by
      have hm' : Measurable (fun z : P => ENNReal.ofReal (ρ (t.1, z))) :=
        (hρ_m.comp measurable_prodMk_left).ennreal_ofReal
      have hmW' : Measurable (fun z : P => ENNReal.ofReal (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := hmW
      have hpw' (z : P) : ENNReal.ofReal ((1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * ρ (t.1, z)) =
          ENNReal.ofReal (ρ (t.1, z)) * ENNReal.ofReal (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
        rw [mul_comm, ENNReal.ofReal_mul' (by positivity)]
      simp_rw [hpw']
      have hwd' := lintegral_withDensity_eq_lintegral_mul volume hm' hmW'
      dsimp only [Pi.mul_apply] at hwd'
      rw [← hwd', ← hρ_vol t, ← hQ_marg t,
        ProbabilityMeasure.toMeasure_map, lintegral_map hmW (ContinuousMap.measurable_eval t)]
      refine (lintegral_mono fun γ => ENNReal.ofReal_le_ofReal (hΨ_dom γ t)).trans_lt ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hΨ_int (Eventually.of_forall hΨ_nn)]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩
  have hwt_L1_bound (R : ℝ) (hR : R₀ ≤ R) (t : Icc 0 T) :
      ∫ z, (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * |ρR R (t.1, z) - ρ (t.1, z)| ≤
        ((pR R)⁻¹ - 1) * (∫ γ, Ψ γ ∂(Q : Measure C(Icc 0 T, P))) +
          ∫ γ in (pathBall d hT R)ᶜ, Ψ γ ∂(Q : Measure C(Icc 0 T, P)) := by
    obtain ⟨hpR_half, hpR_one⟩ := hpR_bounds R hR
    have hpR_pos : 0 < pR R := by linarith
    have hρR_m' := hρR_m R hR
    have hρR_0' := hρR_0 R hR
    have hρR_vol' := hρR_vol R hR t
    let σR : Measure P := ((Q : Measure _).restrict (pathBall d hT R)).map (fun γ => γ t)
    let τR : Measure P := ((Q : Measure _).restrict (pathBall d hT R)ᶜ).map (fun γ => γ t)
    have hsplit_ν : (ν t : Measure P) = σR + τR := by
      have hsplit_Q : (Q : Measure C(Icc 0 T, P)) =
          (Q : Measure _).restrict (pathBall d hT R) +
            (Q : Measure _).restrict (pathBall d hT R)ᶜ :=
        (Measure.restrict_add_restrict_compl (measurableSet_pathBall d hT R)).symm
      rw [← hQ_marg t, ProbabilityMeasure.toMeasure_map, hsplit_Q]
      exact Measure.map_add _ _ (ContinuousMap.measurable_eval t)
    have hσR_wd : σR = volume.withDensity (fun z => ENNReal.ofReal (pR R * ρR R (t.1, z))) := by
      have hQR_eval_smul : (νR R t : Measure P) = ENNReal.ofReal (pR R)⁻¹ • σR := by
        rw [hQR_eval R hR t, ProbabilityMeasure.toMeasure_map, condPathProb_eq_smul_restrict,
          Measure.map_smul _ (ContinuousMap.measurable_eval t).aemeasurable]
      have hσR_smul : σR = ENNReal.ofReal (pR R) • (νR R t : Measure P) := by
        rw [hQR_eval_smul, smul_smul, ← ENNReal.ofReal_mul hpR_pos.le, mul_inv_cancel₀ hpR_pos.ne',
          ENNReal.ofReal_one, one_smul]
      have hm_r : Measurable (fun z : P => ENNReal.ofReal (ρR R (t.1, z))) :=
        (hρR_m'.comp measurable_prodMk_left).ennreal_ofReal
      rw [hσR_smul, hρR_vol', ← withDensity_smul _ hm_r]
      refine withDensity_congr_ae (Eventually.of_forall fun z => ?_)
      change ENNReal.ofReal (pR R) * ENNReal.ofReal (ρR R (t.1, z)) = ENNReal.ofReal (pR R * ρR R (t.1, z))
      rw [ENNReal.ofReal_mul hpR_pos.le]
    have hσR_le : σR ≤ (ν t : Measure P) := by rw [hsplit_ν]; exact Measure.le_add_right le_rfl
    have hρR_t_int : Integrable (fun z => ρR R (t.1, z)) volume :=
      integrable_of_lintegral_ofReal_lt_top (hρR_m'.comp measurable_prodMk_left).aestronglyMeasurable
        (Eventually.of_forall fun z => hρR_0' (t.1, z))
        (by rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hρR_vol']; exact measure_lt_top _ _)
    have hρ_t_int : Integrable (fun z => ρ (t.1, z)) volume :=
      integrable_of_lintegral_ofReal_lt_top (hρ_m.comp measurable_prodMk_left).aestronglyMeasurable
        (Eventually.of_forall fun z => hρ_0 (t.1, z))
        (by rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hρ_vol t]; exact measure_lt_top _ _)
    have hpρ_le : ∀ᵐ z ∂volume, pR R * ρR R (t.1, z) ≤ ρ (t.1, z) := by
      apply ae_le_of_withDensity_le volume (hρR_t_int.const_mul (pR R)) hρ_t_int
        (Eventually.of_forall fun z => mul_nonneg hpR_pos.le (hρR_0' (t.1, z)))
        (Eventually.of_forall fun z => hρ_0 (t.1, z))
      rw [← hσR_wd, ← hρ_vol t]
      exact hσR_le
    have hτR_wd : τR = volume.withDensity (fun z => ENNReal.ofReal (ρ (t.1, z) - pR R * ρR R (t.1, z))) := by
      ext s hs
      have hadd1 : (ν t : Measure P) s = σR s + τR s := by rw [hsplit_ν]; rfl
      have hadd2 : (ν t : Measure P) s = σR s +
          volume.withDensity (fun z => ENNReal.ofReal (ρ (t.1, z) - pR R * ρR R (t.1, z))) s := by
        have hm1 : Measurable (fun z : P => ENNReal.ofReal (pR R * ρR R (t.1, z))) :=
          ((hρR_m'.comp measurable_prodMk_left).const_mul (pR R)).ennreal_ofReal
        rw [hρ_vol t, hσR_wd, ← add_apply, ← withDensity_add_left hm1]
        congr 1
        refine withDensity_congr_ae ?_
        filter_upwards [hpρ_le] with z hz
        dsimp only [Pi.add_apply]
        rw [← ENNReal.ofReal_add (mul_nonneg hpR_pos.le (hρR_0' (t.1, z))) (sub_nonneg.mpr hz),
          add_sub_cancel]
      have hσ_ne_top : σR s ≠ ⊤ := ((hσR_le s).trans_lt (measure_lt_top _ _)).ne
      have hsub := congrArg (· - σR s) (hadd1.symm.trans hadd2)
      rwa [ENNReal.add_sub_cancel_left hσ_ne_top, ENNReal.add_sub_cancel_left hσ_ne_top] at hsub
    let W_z : P → ℝ := fun z => 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
    have hWz_m : Measurable W_z :=
      measurable_const.add ((continuous_fst.norm.pow 2).measurable) |>.add
        ((continuous_snd.norm.pow 2).measurable)
    have hWz_nn (z : P) : 0 ≤ W_z z := by dsimp [W_z]; positivity
    have hσR_lint : (∫⁻ z, ENNReal.ofReal (W_z z * (pR R * ρR R (t.1, z)))) ≤
        ENNReal.ofReal (∫ γ, Ψ γ ∂(Q : Measure C(Icc 0 T, P))) := by
      have hm1 : Measurable (fun z => ENNReal.ofReal (pR R * ρR R (t.1, z))) :=
        ((hρR_m'.comp measurable_prodMk_left).const_mul (pR R)).ennreal_ofReal
      calc
        _ = ∫⁻ z, ENNReal.ofReal (pR R * ρR R (t.1, z)) * ENNReal.ofReal (W_z z) := by
          refine lintegral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only; rw [mul_comm, ENNReal.ofReal_mul' (hWz_nn z)]
        _ = ∫⁻ z, ENNReal.ofReal (W_z z) ∂σR := by
          rw [hσR_wd]
          have h1 := lintegral_withDensity_eq_lintegral_mul volume hm1 hWz_m.ennreal_ofReal
          dsimp only [Pi.mul_apply] at h1
          exact h1.symm
        _ ≤ ∫⁻ z, ENNReal.ofReal (W_z z) ∂(ν t : Measure P) := lintegral_mono' hσR_le le_rfl
        _ = ∫⁻ γ, ENNReal.ofReal (W_z (γ t)) ∂(Q : Measure C(Icc 0 T, P)) := by
          rw [← hQ_marg t, ProbabilityMeasure.toMeasure_map,
            lintegral_map hWz_m.ennreal_ofReal (ContinuousMap.measurable_eval t)]
        _ ≤ ∫⁻ γ, ENNReal.ofReal (Ψ γ) ∂(Q : Measure C(Icc 0 T, P)) :=
          lintegral_mono fun γ => ENNReal.ofReal_le_ofReal (hΨ_dom γ t)
        _ = ENNReal.ofReal (∫ γ, Ψ γ ∂(Q : Measure C(Icc 0 T, P))) :=
          (ofReal_integral_eq_lintegral_ofReal hΨ_int (Eventually.of_forall hΨ_nn)).symm
    have hτR_lint : (∫⁻ z, ENNReal.ofReal (W_z z * (ρ (t.1, z) - pR R * ρR R (t.1, z)))) ≤
        ENNReal.ofReal (∫ γ in (pathBall d hT R)ᶜ, Ψ γ ∂(Q : Measure C(Icc 0 T, P))) := by
      have hm2 : Measurable (fun z => ENNReal.ofReal (ρ (t.1, z) - pR R * ρR R (t.1, z))) :=
        ((hρ_m.comp measurable_prodMk_left).sub
          ((hρR_m'.comp measurable_prodMk_left).const_mul (pR R))).ennreal_ofReal
      calc
        _ = ∫⁻ z, ENNReal.ofReal (ρ (t.1, z) - pR R * ρR R (t.1, z)) * ENNReal.ofReal (W_z z) := by
          refine lintegral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only; rw [mul_comm, ENNReal.ofReal_mul' (hWz_nn z)]
        _ = ∫⁻ z, ENNReal.ofReal (W_z z) ∂τR := by
          rw [hτR_wd]
          have h1 := lintegral_withDensity_eq_lintegral_mul volume hm2 hWz_m.ennreal_ofReal
          dsimp only [Pi.mul_apply] at h1
          exact h1.symm
        _ = ∫⁻ γ in (pathBall d hT R)ᶜ, ENNReal.ofReal (W_z (γ t)) ∂(Q : Measure C(Icc 0 T, P)) := by
          dsimp only [τR]; rw [lintegral_map hWz_m.ennreal_ofReal (ContinuousMap.measurable_eval t)]
        _ ≤ ∫⁻ γ in (pathBall d hT R)ᶜ, ENNReal.ofReal (Ψ γ) ∂(Q : Measure C(Icc 0 T, P)) :=
          setLIntegral_mono' (measurableSet_pathBall d hT R).compl fun γ _ =>
            ENNReal.ofReal_le_ofReal (hΨ_dom γ t)
        _ = ENNReal.ofReal (∫ γ in (pathBall d hT R)ᶜ, Ψ γ ∂(Q : Measure C(Icc 0 T, P))) :=
          (ofReal_integral_eq_lintegral_ofReal hΨ_int.restrict (Eventually.of_forall hΨ_nn)).symm
    have hp_nn : 0 ≤ (pR R)⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hpR_pos).mpr hpR_one)
    have hwt_lint : (∫⁻ z, ENNReal.ofReal (W_z z * |ρR R (t.1, z) - ρ (t.1, z)|)) ≤
        ENNReal.ofReal (((pR R)⁻¹ - 1) * (∫ γ, Ψ γ ∂(Q : Measure C(Icc 0 T, P))) +
          ∫ γ in (pathBall d hT R)ᶜ, Ψ γ ∂(Q : Measure C(Icc 0 T, P))) := by
      have h1 : ∀ᵐ z ∂volume, ENNReal.ofReal (W_z z * |ρR R (t.1, z) - ρ (t.1, z)|) ≤
          ENNReal.ofReal ((pR R)⁻¹ - 1) * ENNReal.ofReal (W_z z * (pR R * ρR R (t.1, z))) +
            ENNReal.ofReal (W_z z * (ρ (t.1, z) - pR R * ρR R (t.1, z))) := by
        filter_upwards [hpρ_le] with z hz
        have hle' := mul_le_mul_of_nonneg_left
          (abs_sub_split_bound hpR_pos hpR_one (hρR_0' (t.1, z)) hz) (hWz_nn z)
        have h_eq' : W_z z * ((pR R)⁻¹ - 1) * (pR R * ρR R (t.1, z)) =
            ((pR R)⁻¹ - 1) * (W_z z * (pR R * ρR R (t.1, z))) := by ring
        calc
          ENNReal.ofReal (W_z z * |ρR R (t.1, z) - ρ (t.1, z)|) ≤
              ENNReal.ofReal (((pR R)⁻¹ - 1) * (W_z z * (pR R * ρR R (t.1, z))) +
                W_z z * (ρ (t.1, z) - pR R * ρR R (t.1, z))) :=
            ENNReal.ofReal_le_ofReal (by linarith)
          _ ≤ ENNReal.ofReal (((pR R)⁻¹ - 1) * (W_z z * (pR R * ρR R (t.1, z)))) +
                ENNReal.ofReal (W_z z * (ρ (t.1, z) - pR R * ρR R (t.1, z))) :=
            ENNReal.ofReal_add_le
          _ = ENNReal.ofReal ((pR R)⁻¹ - 1) * ENNReal.ofReal (W_z z * (pR R * ρR R (t.1, z))) +
                ENNReal.ofReal (W_z z * (ρ (t.1, z) - pR R * ρR R (t.1, z))) := by
            rw [ENNReal.ofReal_mul hp_nn]
      have h_rhs1 : (∫⁻ z, ENNReal.ofReal ((pR R)⁻¹ - 1) *
          ENNReal.ofReal (W_z z * (pR R * ρR R (t.1, z)))) ≤
          ENNReal.ofReal (((pR R)⁻¹ - 1) * ∫ γ, Ψ γ ∂(Q : Measure C(Icc 0 T, P))) := by
        have hm_lhs : Measurable (fun z : P => ENNReal.ofReal (W_z z * (pR R * ρR R (t.1, z)))) :=
          (hWz_m.mul ((hρR_m'.comp measurable_prodMk_left).const_mul (pR R))).ennreal_ofReal
        rw [lintegral_const_mul _ hm_lhs, ENNReal.ofReal_mul hp_nn]
        exact mul_le_mul' le_rfl hσR_lint
      calc
        _ ≤ ∫⁻ z, (ENNReal.ofReal ((pR R)⁻¹ - 1) * ENNReal.ofReal (W_z z * (pR R * ρR R (t.1, z))) +
              ENNReal.ofReal (W_z z * (ρ (t.1, z) - pR R * ρR R (t.1, z)))) :=
          lintegral_mono_ae h1
        _ = (∫⁻ z, ENNReal.ofReal ((pR R)⁻¹ - 1) * ENNReal.ofReal (W_z z * (pR R * ρR R (t.1, z)))) +
              ∫⁻ z, ENNReal.ofReal (W_z z * (ρ (t.1, z) - pR R * ρR R (t.1, z))) :=
          lintegral_add_left (Measurable.const_mul
            ((hWz_m.mul ((hρR_m'.comp measurable_prodMk_left).const_mul (pR R))).ennreal_ofReal) _) _
        _ ≤ ENNReal.ofReal (((pR R)⁻¹ - 1) * ∫ γ, Ψ γ ∂(Q : Measure C(Icc 0 T, P))) +
              ENNReal.ofReal (∫ γ in (pathBall d hT R)ᶜ, Ψ γ ∂(Q : Measure C(Icc 0 T, P))) :=
          add_le_add h_rhs1 hτR_lint
        _ = _ := by
          rw [ENNReal.ofReal_add (mul_nonneg hp_nn (integral_nonneg hΨ_nn)) (integral_nonneg hΨ_nn)]
    rw [← ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hp_nn (integral_nonneg hΨ_nn))
        (integral_nonneg hΨ_nn)),
      ← ENNReal.toReal_ofReal (integral_nonneg fun z => mul_nonneg (hWz_nn z) (abs_nonneg _)),
      ofReal_integral_eq_lintegral_ofReal (hwt_L1_int R hR t)
        (Eventually.of_forall fun z => mul_nonneg (hWz_nn z) (abs_nonneg _))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hwt_lint
  have hwt_L1_unif : ∀ ε > 0, ∀ᶠ R in atTop, ∀ t : Icc 0 T,
      ∫ z, (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * |ρR R (t.1, z) - ρ (t.1, z)| ≤ ε := by
    intro ε hε
    have htend_rhs : Tendsto (fun R : ℝ =>
        ((pR R)⁻¹ - 1) * (∫ γ, Ψ γ ∂(Q : Measure C(Icc 0 T, P))) +
          ∫ γ in (pathBall d hT R)ᶜ, Ψ γ ∂(Q : Measure C(Icc 0 T, P))) atTop (𝓝 0) := by
      simpa using (htend_pR_inv.mul_const (∫ γ, Ψ γ ∂(Q : Measure C(Icc 0 T, P)))).add htend_tail_Ψ
    filter_upwards [eventually_ge_atTop R₀, htend_rhs.eventually (Metric.ball_mem_nhds 0 hε)]
      with R hR hball t
    have h1 : |((pR R)⁻¹ - 1) * (∫ γ, Ψ γ ∂(Q : Measure C(Icc 0 T, P))) +
        ∫ γ in (pathBall d hT R)ᶜ, Ψ γ ∂(Q : Measure C(Icc 0 T, P))| < ε := by
      simpa [Real.dist_eq] using Metric.mem_ball.mp hball
    have hle : ((pR R)⁻¹ - 1) * (∫ γ, Ψ γ ∂(Q : Measure C(Icc 0 T, P))) +
        ∫ γ in (pathBall d hT R)ᶜ, Ψ γ ∂(Q : Measure C(Icc 0 T, P)) ≤ ε := by
      linarith [le_abs_self (((pR R)⁻¹ - 1) * (∫ γ, Ψ γ ∂(Q : Measure C(Icc 0 T, P))) +
        ∫ γ in (pathBall d hT R)ᶜ, Ψ γ ∂(Q : Measure C(Icc 0 T, P)))]
    exact (hwt_L1_bound R hR t).trans hle
  refine ⟨hwt_L1_int, hwt_L1_unif, fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop R₀, hwt_L1_unif (ε ^ 2 / 2) (by positivity)]
    with R hR hunif t
  have hρR_m' := hρR_m R hR
  have hρR_0' := hρR_0 R hR
  have hρR_vol' := hρR_vol R hR t
  let μ_phase : Measure Phase := (volume : Measure P).map (WithLp.toLp 2)
  have h_toLp_m : Measurable (WithLp.toLp 2 : P → Phase) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous.measurable
  have h_ofLp_m : Measurable (WithLp.ofLp : Phase → P) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V V).continuous.measurable
  have h_wd_phase (ν₁ : ProbabilityMeasure P) {r : P → ℝ} (hr_m : Measurable r)
      (hwd : (ν₁ : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (r z))) :
      ((ν₁.map (WithLp.toLp 2) : ProbabilityMeasure Phase) : Measure Phase) =
        μ_phase.withDensity (fun x => ENNReal.ofReal (r (WithLp.ofLp x))) := by
    ext s hs
    have hm_r : Measurable (fun x : Phase => ENNReal.ofReal (r (WithLp.ofLp x))) :=
      (hr_m.comp h_ofLp_m).ennreal_ofReal
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply h_toLp_m hs, hwd,
      withDensity_apply _ (h_toLp_m hs), withDensity_apply _ hs,
      Measure.restrict_map h_toLp_m hs,
      lintegral_map hm_r h_toLp_m]
  have hw2 := wasserstein_two_sq_le_two_lintegral_norm_sq_sub μ_phase
    ((νR R t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2))
    ((hρR_m'.comp measurable_prodMk_left).comp h_ofLp_m)
    ((hρ_m.comp measurable_prodMk_left).comp h_ofLp_m)
    (Eventually.of_forall fun x => hρR_0' (t.1, WithLp.ofLp x))
    (Eventually.of_forall fun x => hρ_0 (t.1, WithLp.ofLp x))
    (h_wd_phase (νR R t) (hρR_m'.comp measurable_prodMk_left) hρR_vol')
    (h_wd_phase (ν t) (hρ_m.comp measurable_prodMk_left) (hρ_vol t))
  have hlint_bound : (∫⁻ x : Phase, ‖x‖ₑ ^ (2 : ℝ) *
      ENNReal.ofReal |ρR R (t.1, WithLp.ofLp x) - ρ (t.1, WithLp.ofLp x)| ∂μ_phase) ≤
      ENNReal.ofReal (ε ^ 2 / 2) := by
    simp_rw [ENNReal.rpow_two]
    have hm_integrand : Measurable (fun x : Phase =>
        ‖x‖ₑ ^ 2 * ENNReal.ofReal |ρR R (t.1, WithLp.ofLp x) - ρ (t.1, WithLp.ofLp x)|) :=
      (continuous_eNorm.measurable.pow_const 2).mul
        ((continuous_abs.measurable.comp
          (((hρR_m'.comp measurable_prodMk_left).sub (hρ_m.comp measurable_prodMk_left)).comp
            h_ofLp_m)).ennreal_ofReal)
    rw [lintegral_map hm_integrand h_toLp_m]
    have hpw (z : P) : ‖WithLp.toLp 2 z‖ₑ ^ 2 * ENNReal.ofReal |ρR R (t.1, z) - ρ (t.1, z)| ≤
        ENNReal.ofReal ((1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * |ρR R (t.1, z) - ρ (t.1, z)|) := by
      have heq : ‖WithLp.toLp 2 z‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
      have hsq : ‖WithLp.toLp 2 z‖ₑ ^ 2 = ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), heq]
      rw [hsq, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    refine (lintegral_mono hpw).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hwt_L1_int R hR t)
      (Eventually.of_forall fun _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (hunif t)
  have hsq_le : wasserstein 2 ((νR R t).map (WithLp.toLp 2))
      ((ν t).map (WithLp.toLp 2)) ^ (2 : ℝ) ≤ (ENNReal.ofReal ε) ^ (2 : ℝ) := by
    refine hw2.trans ((mul_le_mul_of_nonneg_left hlint_bound (by simp)).trans_eq ?_)
    rw [← show ENNReal.ofReal 2 = 2 from by norm_num, ← ENNReal.ofReal_mul (by positivity),
      show (2 : ℝ) * (ε ^ 2 / 2) = ε ^ 2 by ring, ENNReal.rpow_two, ENNReal.ofReal_pow hε.le]
  simpa only [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one] using ENNReal.rpow_le_rpow hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)

open Classical in
private theorem restricted_action_and_current_tendsto
    (T : ℝ) (hT : 0 ≤ T)
    (ν : C(Icc 0 T, ProbabilityMeasure P)) (Q : ProbabilityMeasure C(Icc 0 T, P))
    (hQ_marg : ∀ t : Icc 0 T, Q.map (fun γ => γ t) = ν t)
    (A : Z → V) (hA : Measurable A)
    (hact_orig_fin : (∫⁻ p, ENNReal.ofReal (‖A p‖ ^ 2) ∂occupationMeasure hT ν) < ⊤)
    (ρ : Z → ℝ) (hρ_m : Measurable ρ) (hρ_0 : ∀ p, 0 ≤ ρ p)
    (hocc_orig_wd : occupationMeasure hT ν =
      ((volume.restrict (Ioo 0 T)).prod volume).withDensity (fun p => ENNReal.ofReal (ρ p)))
    (F : Z → V) (hF_m : Measurable F)
    (hFA : ∀ᵐ p ∂((volume.restrict (Ioo 0 T)).prod volume), ρ p • A p = F p)
    (hact_orig_eq : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)) =
      ∫⁻ p, ENNReal.ofReal (‖A p‖ ^ 2) ∂occupationMeasure hT ν)
    (R₀ : ℝ) (hhalf : ∀ R, R₀ ≤ R → (1 / 2 : ℝ≥0∞) < (Q : Measure _) (pathBall d hT R))
    (hne : ∀ R, R₀ ≤ R → (Q : Measure _) (pathBall d hT R) ≠ 0)
    (νR : ℝ → C(Icc 0 T, ProbabilityMeasure P)) (ρR : ℝ → Z → ℝ) (FR : ℝ → Z → V)
    (hQR_marg : ∀ R (hR : R₀ ≤ R) (t : Icc 0 T),
      (condPathProb hT Q R (hne R hR)).map (fun γ => γ t) = νR R t)
    (hρR_m : ∀ R, R₀ ≤ R → Measurable (ρR R))
    (hFR_m : ∀ R, R₀ ≤ R → Measurable (FR R))
    (hρR_0 : ∀ R, R₀ ≤ R → ∀ p, 0 ≤ ρR R p)
    (hFR_eq_smul : ∀ R, R₀ ≤ R → ∀ p, FR R p = ρR R p • A p)
    (hρR_vol : ∀ R, R₀ ≤ R → ∀ t : Icc 0 T, (νR R t : Measure P) =
      volume.withDensity (fun z => ENNReal.ofReal (ρR R (t.1, z))))
    (hact_R_eq : ∀ R, R₀ ≤ R → (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖FR R p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR R p)) =
      ((Q : Measure C(Icc 0 T, P)) (pathBall d hT R))⁻¹ *
        ∫⁻ t in Ioo 0 T, ∫⁻ γ in pathBall d hT R,
          ENNReal.ofReal (‖A (t, γ (projIcc 0 T hT t))‖ ^ 2) ∂(Q : Measure C(Icc 0 T, P))) :
    Tendsto (fun R => (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖FR R p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR R p)).toReal) atTop
      (𝓝 (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)).toReal) ∧
    Tendsto (fun R => ∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖FR R p - F p‖) atTop (𝓝 0) := by
  have htend_ball := tendsto_measure_pathBall hT Q
  let pR : ℝ → ℝ := fun R => ((Q : Measure C(Icc 0 T, P)) (pathBall d hT R)).toReal
  have htend_pR : Tendsto pR atTop (𝓝 1) := by
    have h1 : Tendsto (fun R => ((Q : Measure C(Icc 0 T, P)) (pathBall d hT R)).toReal) atTop
        (𝓝 (1 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal (by simp)).tendsto.comp htend_ball
    simpa only [ENNReal.toReal_one] using h1
  have htend_pR_inv : Tendsto (fun R => (pR R)⁻¹ - 1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R => (pR R)⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
      (tendsto_inv₀ one_ne_zero).comp htend_pR
    simpa only [inv_one, sub_self] using h1.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hpR_bounds (R : ℝ) (hR : R₀ ≤ R) : (1 / 2 : ℝ) ≤ pR R ∧ pR R ≤ 1 := by
    have hpR_lt : (Q : Measure C(Icc 0 T, P)) (pathBall d hT R) ≠ ⊤ := measure_ne_top _ _
    have h1 : (1 / 2 : ℝ) ≤ pR R := by
      simpa [pR] using ENNReal.toReal_mono hpR_lt (hhalf R hR).le
    have h1_prob : (Q : Measure C(Icc 0 T, P)) (pathBall d hT R) ≤ 1 := prob_le_one
    have h2 : pR R ≤ 1 := by
      simpa [pR] using ENNReal.toReal_mono (by simp) h1_prob
    exact ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · apply tendsto_of_seq_tendsto
    intro ns hns
    have hev : ∀ᶠ n in atTop, R₀ ≤ ns n := (tendsto_atTop.mp hns) R₀
    let Φ : ℝ × C(Icc 0 T, P) → Z := fun p => (p.1, p.2 (projIcc 0 T hT p.1))
    have hΦ_m : Measurable Φ :=
      (continuous_fst.prodMk (continuous_eval.comp
        (continuous_snd.prodMk ((continuous_projIcc (a := 0) (b := T) (h := hT)).comp
          continuous_fst)))).measurable
    let F_A : ℝ × C(Icc 0 T, P) → ℝ≥0∞ := fun p => ENNReal.ofReal (‖A (Φ p)‖ ^ 2)
    have hFA_m : Measurable F_A := ((hA.norm.pow_const 2).ennreal_ofReal).comp hΦ_m
    let μ_prod : Measure (ℝ × C(Icc 0 T, P)) :=
      (volume.restrict (Ioo 0 T)).prod (Q : Measure C(Icc 0 T, P))
    have htend_sub : Tendsto (fun n => ∫⁻ t in Ioo 0 T, ∫⁻ γ in pathBall d hT (ns n),
        ENNReal.ofReal (‖A (t, γ (projIcc 0 T hT t))‖ ^ 2) ∂(Q : Measure C(Icc 0 T, P)))
        atTop (𝓝 (∫⁻ p, ENNReal.ofReal (‖A p‖ ^ 2) ∂occupationMeasure hT ν)) := by
      have hμ_int : (∫⁻ p, F_A p ∂μ_prod) < ⊤ := by
        rw [← lintegral_map ((hA.norm.pow_const 2).ennreal_ofReal) hΦ_m,
          ← occupationMeasure_eq_map_eval hT ν Q hQ_marg]
        exact hact_orig_fin
      have h_eq (n : ℕ) : (∫⁻ t in Ioo 0 T, ∫⁻ γ in pathBall d hT (ns n),
          ENNReal.ofReal (‖A (t, γ (projIcc 0 T hT t))‖ ^ 2) ∂(Q : Measure C(Icc 0 T, P))) =
          ∫⁻ p, (univ ×ˢ pathBall d hT (ns n)).indicator F_A p ∂μ_prod := by
        rw [lintegral_prod _ (hFA_m.indicator
          (MeasurableSet.univ.prod (measurableSet_pathBall d hT (ns n)))).aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioo (fun t _ => ?_)
        rw [← lintegral_indicator (measurableSet_pathBall d hT (ns n))]
        refine lintegral_congr_ae (Eventually.of_forall fun γ => ?_)
        by_cases hγ : γ ∈ pathBall d hT (ns n) <;> simp [hγ, F_A, Φ]
      simp_rw [h_eq]
      rw [occupationMeasure_eq_map_eval hT ν Q hQ_marg,
        lintegral_map ((hA.norm.pow_const 2).ennreal_ofReal) hΦ_m]
      refine tendsto_lintegral_filter_of_dominated_convergence F_A
        (Eventually.of_forall fun n => hFA_m.indicator
          (MeasurableSet.univ.prod (measurableSet_pathBall d hT (ns n))))
        (Eventually.of_forall fun n => Eventually.of_forall fun p => indicator_le_self _ _ _) hμ_int.ne
        (Eventually.of_forall fun p => ?_)
      have hcont : Continuous (fun t : Icc 0 T => ‖(p.2 t).1‖ ^ 2 + ‖(p.2 t).2‖ ^ 2) :=
        ((continuous_fst.comp p.2.continuous).norm.pow 2).add
          ((continuous_snd.comp p.2.continuous).norm.pow 2)
      obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hcont.continuousOn
      obtain ⟨N, hN⟩ := exists_nat_ge (max B 1)
      have hmemN : p.2 ∈ pathBall d hT (N : ℝ) := fun t => by
        have ht1 : ‖(p.2 t).1‖ ^ 2 + ‖(p.2 t).2‖ ^ 2 ≤ B := hB ⟨t, mem_univ t, rfl⟩
        have h1N : (1 : ℝ) ≤ N := (le_max_right B 1).trans hN
        have hBN : B ≤ (N : ℝ) := (le_max_left B 1).trans hN
        nlinarith
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_atTop.mp hns) N] with n hn
      simp [F_A, pathBall_mono d hT (Nat.cast_nonneg N) hn hmemN]
    have hprod_enn : Tendsto (fun n => ∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖FR (ns n) p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR (ns n) p))
        atTop (𝓝 (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p))) := by
      rw [hact_orig_eq]
      have hinv : Tendsto (fun n => ((Q : Measure C(Icc 0 T, P)) (pathBall d hT (ns n)))⁻¹)
          atTop (𝓝 (1 : ℝ≥0∞)) := by
        have h1 : Tendsto (fun n => ENNReal.ofReal ((pR (ns n))⁻¹)) atTop (𝓝 (ENNReal.ofReal 1⁻¹)) :=
          ENNReal.tendsto_ofReal ((tendsto_inv₀ one_ne_zero).comp
            ((ENNReal.continuousAt_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).tendsto.comp (htend_ball.comp hns)))
        rw [inv_one, ENNReal.ofReal_one] at h1
        refine h1.congr' ?_
        filter_upwards [hev] with n hn
        obtain ⟨hpR_half, _⟩ := hpR_bounds (ns n) hn
        have hpR_pos : 0 < pR (ns n) := by linarith
        have hpR_lt : (Q : Measure C(Icc 0 T, P)) (pathBall d hT (ns n)) < ⊤ :=
          measure_lt_top _ _
        rw [ENNReal.ofReal_inv_of_pos hpR_pos, ENNReal.ofReal_toReal hpR_lt.ne]
      have hmul := ENNReal.Tendsto.mul hinv (Or.inl one_ne_zero) htend_sub
        (Or.inr (by simp : (1 : ℝ≥0∞) ≠ ⊤))
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [hev] with n hn
      exact (hact_R_eq (ns n) hn).symm
    have horig_ne_top : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)) ≠ ⊤ := by
      rw [hact_orig_eq]; exact hact_orig_fin.ne
    exact (ENNReal.continuousAt_toReal horig_ne_top).tendsto.comp hprod_enn
  · apply tendsto_of_seq_tendsto
    intro ns hns
    have hev : ∀ᶠ n in atTop, R₀ ≤ ns n := (tendsto_atTop.mp hns) R₀
    let τ : Measure ℝ := volume.restrict (Ioo 0 T)
    have hΩ_eq : (volume : Measure Z).restrict (Ioo 0 T ×ˢ (univ : Set P)) = τ.prod volume := by
      rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
    have hA_η_int : Integrable (fun p : Z => ‖A p‖) (occupationMeasure hT ν) :=
      integrable_two_norm_of_lintegral_sq_lt_top hA.norm.aestronglyMeasurable
        (by simpa only [norm_norm] using hact_orig_fin)
    let Φ : ℝ × C(Icc 0 T, P) → Z := fun p => (p.1, p.2 (projIcc 0 T hT p.1))
    have hΦ_m : Measurable Φ :=
      (continuous_fst.prodMk (continuous_eval.comp
        (continuous_snd.prodMk ((continuous_projIcc (a := 0) (b := T) (h := hT)).comp
          continuous_fst)))).measurable
    let μ_prod : Measure (ℝ × C(Icc 0 T, P)) := τ.prod (Q : Measure C(Icc 0 T, P))
    have hA_prod_int : Integrable (fun p : ℝ × C(Icc 0 T, P) => ‖A (Φ p)‖) μ_prod := by
      have hA' : Integrable (fun p : Z => ‖A p‖)
          (((volume.restrict (Ioo 0 T)).prod (Q : Measure _)).map Φ) := by
        rwa [← occupationMeasure_eq_map_eval hT ν Q hQ_marg]
      exact (integrable_map_measure hA'.aestronglyMeasurable hΦ_m.aemeasurable).mp hA'
    have htend_tail_A : Tendsto (fun n => ∫ p in univ ×ˢ (pathBall d hT (ns n))ᶜ,
        ‖A (Φ p)‖ ∂μ_prod) atTop (𝓝 0) := by
      have h_eq (n : ℕ) : (∫ p in univ ×ˢ (pathBall d hT (ns n))ᶜ, ‖A (Φ p)‖ ∂μ_prod) =
          ∫ p, (univ ×ˢ (pathBall d hT (ns n))ᶜ).indicator (fun p => ‖A (Φ p)‖) p ∂μ_prod :=
        (integral_indicator (MeasurableSet.univ.prod (measurableSet_pathBall d hT (ns n)).compl)).symm
      simp_rw [h_eq]
      conv_rhs => rw [← MeasureTheory.integral_zero (μ := μ_prod) (G := ℝ)]
      refine tendsto_integral_of_dominated_convergence (fun p => ‖A (Φ p)‖)
        (fun n => ((hA.norm.comp hΦ_m).indicator
          (MeasurableSet.univ.prod (measurableSet_pathBall d hT (ns n)).compl)).aestronglyMeasurable)
        hA_prod_int ?_ (Eventually.of_forall fun p => ?_)
      · intro n; filter_upwards with p
        by_cases hp : p ∈ univ ×ˢ (pathBall d hT (ns n))ᶜ <;> simp [hp]
      · have hcont : Continuous (fun t : Icc 0 T => ‖(p.2 t).1‖ ^ 2 + ‖(p.2 t).2‖ ^ 2) :=
          ((continuous_fst.comp p.2.continuous).norm.pow 2).add
            ((continuous_snd.comp p.2.continuous).norm.pow 2)
        obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hcont.continuousOn
        obtain ⟨N, hN⟩ := exists_nat_ge (max B 1)
        have hmemN : p.2 ∈ pathBall d hT (N : ℝ) := fun t => by
          have ht1 : ‖(p.2 t).1‖ ^ 2 + ‖(p.2 t).2‖ ^ 2 ≤ B := hB ⟨t, mem_univ t, rfl⟩
          have h1N : (1 : ℝ) ≤ N := (le_max_right B 1).trans hN
          have hBN : B ≤ (N : ℝ) := (le_max_left B 1).trans hN
          nlinarith
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_atTop.mp hns) N] with n hn
        simp [pathBall_mono d hT (Nat.cast_nonneg N) hn hmemN]
    have hbound_n : ∀ᶠ n in atTop,
        ∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖FR (ns n) p - F p‖ ≤
          ((pR (ns n))⁻¹ - 1) * (∫ p, ‖A p‖ ∂occupationMeasure hT ν) +
            ∫ p in univ ×ˢ (pathBall d hT (ns n))ᶜ, ‖A (Φ p)‖ ∂μ_prod := by
      filter_upwards [hev] with n hn
      let R := ns n
      obtain ⟨hpR_half, hpR_one⟩ := hpR_bounds R hn
      have hpR_pos : 0 < pR R := by linarith
      have hρR_m' := hρR_m R hn
      have hFR_m' := hFR_m R hn
      have hρR_0' := hρR_0 R hn
      have hρR_vol' := hρR_vol R hn
      let σ_st : Measure Z := (τ.prod ((Q : Measure _).restrict (pathBall d hT R))).map Φ
      let τ_st : Measure Z := (τ.prod ((Q : Measure _).restrict (pathBall d hT R)ᶜ)).map Φ
      have hsplit_η : occupationMeasure hT ν = σ_st + τ_st := by
        rw [occupationMeasure_eq_map_eval hT ν Q hQ_marg]
        have hsplit_prod : μ_prod =
            τ.prod ((Q : Measure _).restrict (pathBall d hT R)) +
              τ.prod ((Q : Measure _).restrict (pathBall d hT R)ᶜ) := by
          dsimp [μ_prod]
          rw [← Measure.prod_add, Measure.restrict_add_restrict_compl (measurableSet_pathBall d hT R)]
        conv_lhs => rw [show (τ.prod (Q : Measure C(Icc 0 T, P))) = μ_prod from rfl, hsplit_prod]
        exact Measure.map_add _ _ hΦ_m
      have hocc_R_wd : occupationMeasure hT (νR R) =
          (τ.prod volume).withDensity (fun p => ENNReal.ofReal (ρR R p)) :=
        occupationMeasure_eq_withDensity_prod_of_aemeasurable hT (νR R) volume hρR_m'.aemeasurable
          hρR_vol'
      have hσ_wd : σ_st = (τ.prod volume).withDensity (fun p => ENNReal.ofReal (pR R * ρR R p)) := by
        have hocc_R_eq : occupationMeasure hT (νR R) = ENNReal.ofReal (pR R)⁻¹ • σ_st := by
          rw [occupationMeasure_eq_map_eval hT (νR R) (condPathProb hT Q R (hne R hn))
              (hQR_marg R hn), condPathProb_eq_smul_restrict, Measure.prod_smul_right,
            Measure.map_smul _ hΦ_m.aemeasurable]
        have hσ_smul : σ_st = ENNReal.ofReal (pR R) • occupationMeasure hT (νR R) := by
          rw [hocc_R_eq, smul_smul, ← ENNReal.ofReal_mul hpR_pos.le, mul_inv_cancel₀ hpR_pos.ne',
            ENNReal.ofReal_one, one_smul]
        rw [hσ_smul, hocc_R_wd, ← withDensity_smul _ hρR_m'.ennreal_ofReal]
        refine withDensity_congr_ae (Eventually.of_forall fun p => ?_)
        dsimp only [Pi.smul_apply, smul_eq_mul]
        rw [ENNReal.ofReal_mul hpR_pos.le]
      have hρR_st_int : Integrable (fun p => ρR R p) (τ.prod volume) :=
        integrable_of_lintegral_ofReal_lt_top hρR_m'.aestronglyMeasurable
          (Eventually.of_forall hρR_0')
          (by rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hocc_R_wd]; exact measure_lt_top _ _)
      have hρ_st_int : Integrable (fun p => ρ p) (τ.prod volume) :=
        integrable_of_lintegral_ofReal_lt_top hρ_m.aestronglyMeasurable
          (Eventually.of_forall hρ_0)
          (by rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hocc_orig_wd]; exact measure_lt_top _ _)
      have hpρ_st_le : ∀ᵐ p ∂(τ.prod volume), pR R * ρR R p ≤ ρ p := by
        apply ae_le_of_withDensity_le (τ.prod volume) (hρR_st_int.const_mul (pR R)) hρ_st_int
          (Eventually.of_forall fun p => mul_nonneg hpR_pos.le (hρR_0' p))
          (Eventually.of_forall hρ_0)
        rw [← hσ_wd, ← hocc_orig_wd, hsplit_η]
        exact Measure.le_add_right le_rfl
      have hτ_wd : τ_st = (τ.prod volume).withDensity (fun p => ENNReal.ofReal (ρ p - pR R * ρR R p)) := by
        ext s hs
        have h1 : (occupationMeasure hT ν) s = σ_st s + τ_st s := by rw [hsplit_η]; rfl
        have h2 : (occupationMeasure hT ν) s = σ_st s +
            (τ.prod volume).withDensity (fun p => ENNReal.ofReal (ρ p - pR R * ρR R p)) s := by
          have hm1 : Measurable (fun p => ENNReal.ofReal (pR R * ρR R p)) :=
            (hρR_m'.const_mul (pR R)).ennreal_ofReal
          rw [hocc_orig_wd, hσ_wd, ← add_apply, ← withDensity_add_left hm1]
          congr 1
          refine withDensity_congr_ae ?_
          filter_upwards [hpρ_st_le] with p hp
          dsimp only [Pi.add_apply]
          rw [← ENNReal.ofReal_add (mul_nonneg hpR_pos.le (hρR_0' p)) (sub_nonneg.mpr hp),
            add_sub_cancel]
        have hσ_ne_top : σ_st s ≠ ⊤ := by
          have hle : σ_st s ≤ occupationMeasure hT ν s := by rw [hsplit_η]; exact le_self_add
          exact (hle.trans_lt (measure_lt_top _ _)).ne
        have hsub := congrArg (· - σ_st s) (h1.symm.trans h2)
        rwa [ENNReal.add_sub_cancel_left hσ_ne_top, ENNReal.add_sub_cancel_left hσ_ne_top] at hsub
      have hpw_abs : ∀ᵐ p ∂(τ.prod volume),
          ‖FR R p - F p‖ ≤ ((pR R)⁻¹ - 1) * (‖A p‖ * (pR R * ρR R p)) +
            ‖A p‖ * (ρ p - pR R * ρR R p) := by
        filter_upwards [hFA, hpρ_st_le] with p hfp hp
        rw [hFR_eq_smul R hn p, show F p = ρ p • A p from hfp.symm,
          ← sub_smul, norm_smul, Real.norm_eq_abs]
        have hle' := mul_le_mul_of_nonneg_right
          (abs_sub_split_bound hpR_pos hpR_one (hρR_0' p) hp) (norm_nonneg (A p))
        linarith
      have h_rhs1 : (∫⁻ p, ENNReal.ofReal (‖A p‖ * (pR R * ρR R p)) ∂(τ.prod volume)) ≤
          ENNReal.ofReal (∫ p, ‖A p‖ ∂occupationMeasure hT ν) := by
        have hm1 : Measurable (fun p => ENNReal.ofReal (pR R * ρR R p)) :=
          (hρR_m'.const_mul (pR R)).ennreal_ofReal
        have hpw' (p : Z) : ENNReal.ofReal (‖A p‖ * (pR R * ρR R p)) =
            ENNReal.ofReal (pR R * ρR R p) * ENNReal.ofReal ‖A p‖ := by
          rw [mul_comm, ENNReal.ofReal_mul' (norm_nonneg _)]
        simp_rw [hpw']
        have hwd_m1 := lintegral_withDensity_eq_lintegral_mul (τ.prod volume) hm1 hA.norm.ennreal_ofReal
        dsimp only [Pi.mul_apply] at hwd_m1
        rw [← hwd_m1, ← hσ_wd]
        have hle_meas : σ_st ≤ occupationMeasure hT ν := by rw [hsplit_η]; exact Measure.le_add_right le_rfl
        refine (lintegral_mono' hle_meas le_rfl).trans_eq ?_
        exact (ofReal_integral_eq_lintegral_ofReal hA_η_int (Eventually.of_forall fun _ => norm_nonneg _)).symm
      have h_rhs2 : (∫⁻ p, ENNReal.ofReal (‖A p‖ * (ρ p - pR R * ρR R p)) ∂(τ.prod volume)) =
          ENNReal.ofReal (∫ p in univ ×ˢ (pathBall d hT R)ᶜ, ‖A (Φ p)‖ ∂μ_prod) := by
        have hm2 : Measurable (fun p => ENNReal.ofReal (ρ p - pR R * ρR R p)) :=
          (hρ_m.sub (hρR_m'.const_mul (pR R))).ennreal_ofReal
        have hpw' (p : Z) : ENNReal.ofReal (‖A p‖ * (ρ p - pR R * ρR R p)) =
            ENNReal.ofReal (ρ p - pR R * ρR R p) * ENNReal.ofReal ‖A p‖ := by
          rw [mul_comm, ENNReal.ofReal_mul' (norm_nonneg _)]
        simp_rw [hpw']
        have hwd_m2 := lintegral_withDensity_eq_lintegral_mul (τ.prod volume) hm2 hA.norm.ennreal_ofReal
        dsimp only [Pi.mul_apply, Function.comp_def] at hwd_m2
        rw [← hwd_m2, ← hτ_wd]
        dsimp only [τ_st]
        rw [lintegral_map hA.norm.ennreal_ofReal hΦ_m]
        have hprod_eq : τ.prod ((Q : Measure C(Icc 0 T, P)).restrict (pathBall d hT R)ᶜ) =
            μ_prod.restrict (univ ×ˢ (pathBall d hT R)ᶜ) := by
          dsimp [μ_prod]
          rw [← Measure.prod_restrict, Measure.restrict_univ]
        rw [hprod_eq, ← ofReal_integral_eq_lintegral_ofReal hA_prod_int.restrict
          (Eventually.of_forall fun _ => norm_nonneg _)]
      have hp_nn : 0 ≤ (pR R)⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hpR_pos).mpr hpR_one)
      have h_lint_sub : (∫⁻ p, ENNReal.ofReal ‖FR R p - F p‖ ∂(τ.prod volume)) ≤
          ENNReal.ofReal (((pR R)⁻¹ - 1) * (∫ p, ‖A p‖ ∂occupationMeasure hT ν) +
            ∫ p in univ ×ˢ (pathBall d hT R)ᶜ, ‖A (Φ p)‖ ∂μ_prod) := by
        have hm_term : Measurable (fun p : Z => ENNReal.ofReal (‖A p‖ * (pR R * ρR R p))) :=
          (hA.norm.mul (hρR_m'.const_mul (pR R))).ennreal_ofReal
        calc
          _ ≤ ∫⁻ p, ENNReal.ofReal ((pR R)⁻¹ - 1) * ENNReal.ofReal (‖A p‖ * (pR R * ρR R p)) +
                ENNReal.ofReal (‖A p‖ * (ρ p - pR R * ρR R p)) ∂(τ.prod volume) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hpw_abs] with p hp
            exact (ENNReal.ofReal_le_ofReal hp).trans (ENNReal.ofReal_add_le.trans
              (add_le_add (ENNReal.ofReal_mul hp_nn).le le_rfl))
          _ = (∫⁻ p, ENNReal.ofReal ((pR R)⁻¹ - 1) * ENNReal.ofReal (‖A p‖ * (pR R * ρR R p)) ∂(τ.prod volume)) +
                ∫⁻ p, ENNReal.ofReal (‖A p‖ * (ρ p - pR R * ρR R p)) ∂(τ.prod volume) :=
            lintegral_add_left (Measurable.const_mul hm_term _) _
          _ ≤ ENNReal.ofReal ((pR R)⁻¹ - 1) * ENNReal.ofReal (∫ p, ‖A p‖ ∂occupationMeasure hT ν) +
                ENNReal.ofReal (∫ p in univ ×ˢ (pathBall d hT R)ᶜ, ‖A (Φ p)‖ ∂μ_prod) := by
            rw [lintegral_const_mul _ hm_term]
            exact add_le_add (mul_le_mul' le_rfl h_rhs1) h_rhs2.le
          _ = _ := by
            rw [← ENNReal.ofReal_mul hp_nn, ← ENNReal.ofReal_add
              (mul_nonneg hp_nn (integral_nonneg fun _ => norm_nonneg _))
              (integral_nonneg fun _ => norm_nonneg _)]
      have h_diff_int : Integrable (fun p => ‖FR R p - F p‖) (τ.prod volume) :=
        integrable_of_lintegral_ofReal_lt_top ((hFR_m'.sub hF_m).norm.aestronglyMeasurable)
          (Eventually.of_forall fun _ => norm_nonneg _)
          (h_lint_sub.trans_lt ENNReal.ofReal_lt_top)
      rw [hΩ_eq, ← ENNReal.toReal_ofReal (add_nonneg
          (mul_nonneg hp_nn (integral_nonneg fun _ => norm_nonneg _))
          (integral_nonneg fun _ => norm_nonneg _)),
        ← ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _),
        ofReal_integral_eq_lintegral_ofReal h_diff_int (Eventually.of_forall fun _ => norm_nonneg _)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h_lint_sub
    refine squeeze_zero' (Eventually.of_forall fun _ =>
        setIntegral_nonneg (measurableSet_Ioo.prod MeasurableSet.univ) fun _ _ => norm_nonneg _)
      hbound_n ?_
    have hlim := ((htend_pR_inv.comp hns).mul_const (∫ p, ‖A p‖ ∂occupationMeasure hT ν)).add
      htend_tail_A
    rwa [zero_mul, add_zero] at hlim

open Classical in
private theorem restricted_entropy_convergence
    (T : ℝ) (hT : 0 ≤ T)
    (μ_X : Measure V) [IsProbabilityMeasure μ_X]
    (μ : Measure P) (hμ_prod : μ = μ_X.prod (stdGaussian V))
    (w : P → ℝ) (hw_m : Measurable w) (hw_pos : ∀ z, 0 < w z)
    (hμ_eq : μ = volume.withDensity (fun z => ENNReal.ofReal (w z)))
    (ν : C(Icc 0 T, ProbabilityMeasure P))
    (f : Z → ℝ) (hf_m : Measurable f) (hf0 : ∀ p, 0 ≤ f p)
    (hf_int : ∀ t : ℝ, Integrable (fun z => f (t, z)) μ ∧ (∫ z, f (t, z) ∂μ) = 1 ∧
      (probabilityCurveKernel hT ν t : Measure P) =
        μ.withDensity (fun z => ENNReal.ofReal (f (t, z))))
    (ρ : Z → ℝ) (hρ_eq : ∀ p, ρ p = w p.2 * f p) (hρ_m : Measurable ρ) (hρ_0 : ∀ p, 0 ≤ ρ p)
    (hρ_vol : ∀ t : Icc 0 T, (ν t : Measure P) =
      volume.withDensity (fun z => ENNReal.ofReal (ρ (t.1, z))))
    (M0 : ℝ) (hM0 : ∀ t : Icc 0 T, klDiv (ν t : Measure P) μ ≠ ⊤ ∧
      (klDiv (ν t : Measure P) μ).toReal ≤ M0)
    (Q : ProbabilityMeasure C(Icc 0 T, P)) (R₀ M_ent : ℝ)
    (hhalf : ∀ R, R₀ ≤ R → (1 / 2 : ℝ≥0∞) < (Q : Measure _) (pathBall d hT R))
    (νR : ℝ → C(Icc 0 T, ProbabilityMeasure P))
    (gR : ℝ → Icc 0 T → P → ℝ) (qR : ℝ → Icc 0 T → V → ℝ) (ρR : ℝ → Z → ℝ)
    (hgR_eq_ite : ∀ R, R₀ ≤ R → ∀ (t : Icc 0 T) (z : P),
      gR R t z = if z ∈ Metric.closedBall (0 : P) R then
        ((probabilityCurveKernel hT (νR R)).rnDeriv (Kernel.const ℝ μ) t.1 z).toReal else 0)
    (hqR_def : ∀ R, R₀ ≤ R → ∀ (t : Icc 0 T) (x : V),
      qR R t x = ∫ v, gR R t (x, v) ∂(stdGaussian V))
    (hρR_eq_wg : ∀ R, R₀ ≤ R → ∀ (t : Icc 0 T) (z : P), ρR R (t.1, z) = w z * gR R t z)
    (hρR_m : ∀ R, R₀ ≤ R → Measurable (ρR R))
    (hρR_0 : ∀ R, R₀ ≤ R → ∀ p, 0 ≤ ρR R p)
    (hρR_vol : ∀ R, R₀ ≤ R → ∀ t : Icc 0 T, (νR R t : Measure P) =
      volume.withDensity (fun z => ENNReal.ofReal (ρR R (t.1, z))))
    (hgR_p : ∀ R, R₀ ≤ R → ∀ t : Icc 0 T,
      (∀ z, 0 ≤ gR R t z) ∧ Integrable (gR R t) μ ∧ (∫ z, gR R t z ∂μ) = 1 ∧
      (νR R t : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (gR R t z)) ∧
      ∀ᵐ z ∂μ, gR R t z ≤ (((Q : Measure C(Icc 0 T, P)) (pathBall d hT R)).toReal)⁻¹ * f (t.1, z))
    (hqR_p : ∀ R, R₀ ≤ R → ∀ t : Icc 0 T,
      (∀ x, 0 ≤ qR R t x) ∧ Integrable (qR R t) μ_X ∧ (∫ x, qR R t x ∂μ_X) = 1 ∧
      (νR R t : Measure P).fst = μ_X.withDensity (fun x => ENNReal.ofReal (qR R t x)) ∧
      ∀ᵐ x ∂μ_X, qR R t x ≤
        (((Q : Measure C(Icc 0 T, P)) (pathBall d hT R)).toReal)⁻¹ *
          (∫ v, f (t.1, (x, v)) ∂(stdGaussian V)))
    (hent_R : ∀ R, R₀ ≤ R → ∀ t : Icc 0 T,
      klDiv (νR R t : Measure P) μ ≠ ⊤ ∧ (klDiv (νR R t : Measure P) μ).toReal ≤ M_ent ∧
      klDiv ((νR R t : Measure P).fst) μ_X ≠ ⊤ ∧
      (klDiv ((νR R t : Measure P).fst) μ_X).toReal ≤ M_ent)
    (hwt_L1_int : ∀ R, R₀ ≤ R → ∀ t : Icc 0 T,
      Integrable (fun z => (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * |ρR R (t.1, z) - ρ (t.1, z)|) volume)
    (hwt_L1_unif : ∀ ε > 0, ∀ᶠ R in atTop, ∀ t : Icc 0 T,
      ∫ z, (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * |ρR R (t.1, z) - ρ (t.1, z)| ≤ ε) :
    (∀ t : Icc 0 T, Tendsto (fun R => (klDiv (νR R t : Measure P) μ).toReal)
      atTop (𝓝 (klDiv (ν t : Measure P) μ).toReal)) ∧
    (∀ t : Icc 0 T, Tendsto (fun R => (klDiv ((νR R t : Measure P).fst) μ_X).toReal)
      atTop (𝓝 (klDiv ((ν t : Measure P).fst) μ_X).toReal)) ∧
    Tendsto (fun R => ∫ t in Ioo 0 T, |(klDiv (νR R (projIcc 0 T hT t) : Measure P) μ).toReal -
      (klDiv (ν (projIcc 0 T hT t) : Measure P) μ).toReal|) atTop (𝓝 0) ∧
    Tendsto (fun R => ∫ t in Ioo 0 T, |(klDiv ((νR R (projIcc 0 T hT t) : Measure P).fst) μ_X).toReal -
      (klDiv ((ν (projIcc 0 T hT t) : Measure P).fst) μ_X).toReal|) atTop (𝓝 0) := by
  subst hμ_prod
  have hpR_inv_le (R : ℝ) (hR : R₀ ≤ R) :
      (((Q : Measure C(Icc 0 T, P)) (pathBall d hT R)).toReal)⁻¹ ≤ 2 := by
    have hpR_lt : (Q : Measure C(Icc 0 T, P)) (pathBall d hT R) ≠ ⊤ := measure_ne_top _ _
    have hpR_half : (1 / 2 : ℝ) ≤ ((Q : Measure C(Icc 0 T, P)) (pathBall d hT R)).toReal := by
      simpa using ENNReal.toReal_mono hpR_lt (hhalf R hR).le
    have hpR_pos : 0 < ((Q : Measure C(Icc 0 T, P)) (pathBall d hT R)).toReal := by linarith
    nlinarith [inv_mul_cancel₀ hpR_pos.ne']
  have h_ev_L1_sub (t : Icc 0 T) (ns : ℕ → ℝ) (hns : Tendsto ns atTop atTop)
      (N : ℕ) (hN : ∀ k : ℕ, R₀ ≤ ns (k + N)) :
      ∀ ε > 0, ∀ᶠ k in atTop, ∫ z, |ρR (ns (k + N)) (t.1, z) - ρ (t.1, z)| ≤ ε := by
    intro ε hε
    have hu := (hns.comp (tendsto_add_atTop_nat N)).eventually (hwt_L1_unif ε hε)
    filter_upwards [hu, Eventually.of_forall hN] with k hk hRk
    have h1 : Integrable (fun z => ρR (ns (k + N)) (t.1, z)) volume :=
      integrable_of_lintegral_ofReal_lt_top
        (((hρR_m _ hRk).comp measurable_prodMk_left).aestronglyMeasurable)
        (Eventually.of_forall fun z => hρR_0 _ hRk (t.1, z))
        (by rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hρR_vol _ hRk t]; exact measure_lt_top _ _)
    have h2 : Integrable (fun z => ρ (t.1, z)) volume :=
      integrable_of_lintegral_ofReal_lt_top
        ((hρ_m.comp measurable_prodMk_left).aestronglyMeasurable)
        (Eventually.of_forall fun z => hρ_0 (t.1, z))
        (by rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hρ_vol t]; exact measure_lt_top _ _)
    exact (integral_mono (h1.sub h2).abs (hwt_L1_int _ hRk t) (fun z =>
      le_mul_of_one_le_left (abs_nonneg _) (by linarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]))).trans (hk t)
  have hgR_meas_t (R : ℝ) (hR : R₀ ≤ R) (t : Icc 0 T) : Measurable (gR R t) := by
    have heq : gR R t = fun z : P => if z ∈ Metric.closedBall (0 : P) R then
        ((probabilityCurveKernel hT (νR R)).rnDeriv
          (Kernel.const ℝ (μ_X.prod (stdGaussian V))) t.1 z).toReal else 0 :=
      funext fun z => hgR_eq_ite R hR t z
    rw [heq]
    exact Measurable.ite Metric.isClosed_closedBall.measurableSet
      ((Probability.measurable_toReal_kernel_rnDeriv_const
        (probabilityCurveKernel hT (νR R)) (μ_X.prod (stdGaussian V))).comp measurable_prodMk_left)
      measurable_const
  have hgR_meas_joint (R : ℝ) (hR : R₀ ≤ R) :
      Measurable (fun p : Z => gR R (projIcc 0 T hT p.1) p.2) := by
    have heq : (fun p : Z => gR R (projIcc 0 T hT p.1) p.2) = fun p : Z =>
        if p.2 ∈ Metric.closedBall (0 : P) R then
          ((probabilityCurveKernel hT (νR R)).rnDeriv
            (Kernel.const ℝ (μ_X.prod (stdGaussian V))) (projIcc 0 T hT p.1).1 p.2).toReal else 0 :=
      funext fun p => hgR_eq_ite R hR (projIcc 0 T hT p.1) p.2
    rw [heq]
    exact Measurable.ite (Metric.isClosed_closedBall.measurableSet.preimage measurable_snd)
      ((Probability.measurable_toReal_kernel_rnDeriv_const
        (probabilityCurveKernel hT (νR R)) (μ_X.prod (stdGaussian V))).comp
        (((measurable_subtype_coe.comp (continuous_projIcc (a := 0) (b := T) (h := hT)).measurable).comp
          measurable_fst).prodMk measurable_snd))
      measurable_const
  have h_pw_ent : ∀ t : Icc 0 T,
      Tendsto (fun R => (klDiv (νR R t : Measure P) (μ_X.prod (stdGaussian V))).toReal) atTop
        (𝓝 (klDiv (ν t : Measure P) (μ_X.prod (stdGaussian V))).toReal) := by
    intro t
    apply tendsto_of_seq_tendsto
    intro ns hns
    have hev : ∀ᶠ n in atTop, R₀ ≤ ns n := (tendsto_atTop.mp hns) R₀
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let ns' : ℕ → ℝ := fun k => ns (k + N)
    have hns'_ge (k : ℕ) : R₀ ≤ ns' k := hN (k + N) (Nat.le_add_left N k)
    have hf_m_t : Measurable (fun z => f (t.1, z)) := hf_m.comp measurable_prodMk_left
    have hνt_f : (ν t : Measure P) =
        (μ_X.prod (stdGaussian V)).withDensity (fun z => ENNReal.ofReal (f (t.1, z))) := by
      simpa [probabilityCurveKernel_of_mem hT ν t.2] using (hf_int t.1).2.2
    have hfin_f : klDiv ((μ_X.prod (stdGaussian V)).withDensity (fun z => ENNReal.ofReal (f (t.1, z))))
        (μ_X.prod (stdGaussian V)) ≠ ⊤ := by
      rw [← hνt_f]; exact (hM0 t).1
    have htend_L1 : Tendsto (fun k => ∫ z, ‖gR (ns' k) t z - f (t.1, z)‖ ∂(μ_X.prod (stdGaussian V)))
        atTop (𝓝 0) := by
      have h_eq (k : ℕ) : (∫ z, ‖gR (ns' k) t z - f (t.1, z)‖ ∂(μ_X.prod (stdGaussian V))) =
          ∫ z, |ρR (ns' k) (t.1, z) - ρ (t.1, z)| := by
        rw [hμ_eq, integral_withDensity_eq_integral_toReal_smul₀ hw_m.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (hw_pos z).le, smul_eq_mul, Real.norm_eq_abs,
          ← abs_of_pos (hw_pos z), ← abs_mul]
        congr 1
        rw [mul_sub, hρR_eq_wg (ns' k) (hns'_ge k) t z, hρ_eq (t.1, z)]
      simp_rw [h_eq]
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (h_ev_L1_sub t ns hns N hns'_ge (ε / 2) (half_pos hε))
      refine ⟨K₀, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      exact (hK₀ k hk).trans_lt (half_lt_self hε)
    have hkl := tendsto_klDiv_of_toL1_of_dominated (μ := μ_X.prod (stdGaussian V)) (C := 2) (by norm_num)
      hf_m_t.aemeasurable (Eventually.of_forall fun z => hf0 (t.1, z))
      (hf_int t.1).2.1 hfin_f
      (fun k => (hgR_meas_t (ns' k) (hns'_ge k) t).aemeasurable)
      (fun k => Eventually.of_forall fun z => (hgR_p (ns' k) (hns'_ge k) t).1 z)
      (fun k => (hgR_p (ns' k) (hns'_ge k) t).2.2.1)
      (fun k => by
        filter_upwards [(hgR_p (ns' k) (hns'_ge k) t).2.2.2.2] with z hz
        exact hz.trans (mul_le_mul_of_nonneg_right (hpR_inv_le (ns' k) (hns'_ge k)) (hf0 _)))
      htend_L1
    have hkl_shift : Tendsto (fun k => (klDiv (νR (ns' k) t : Measure P) (μ_X.prod (stdGaussian V))).toReal)
        atTop (𝓝 (klDiv (ν t : Measure P) (μ_X.prod (stdGaussian V))).toReal) := by
      have h_eq1 (k : ℕ) : (νR (ns' k) t : Measure P) =
          (μ_X.prod (stdGaussian V)).withDensity (fun z => ENNReal.ofReal (gR (ns' k) t z)) :=
        (hgR_p (ns' k) (hns'_ge k) t).2.2.2.1
      have hkl2 : Tendsto (fun k => (klDiv ((μ_X.prod (stdGaussian V)).withDensity
          (fun z => ENNReal.ofReal (gR (ns' k) t z))) (μ_X.prod (stdGaussian V))).toReal)
          atTop (𝓝 (klDiv ((μ_X.prod (stdGaussian V)).withDensity
            (fun z => ENNReal.ofReal (f (t.1, z)))) (μ_X.prod (stdGaussian V))).toReal) := hkl.2
      simpa only [← hνt_f, ← h_eq1] using hkl2
    exact (tendsto_add_atTop_iff_nat N).mp hkl_shift
  have h_pw_marg : ∀ t : Icc 0 T,
      Tendsto (fun R => (klDiv ((νR R t : Measure P).fst) μ_X).toReal) atTop
        (𝓝 (klDiv ((ν t : Measure P).fst) μ_X).toReal) := by
    intro t
    apply tendsto_of_seq_tendsto
    intro ns hns
    have hev : ∀ᶠ n in atTop, R₀ ≤ ns n := (tendsto_atTop.mp hns) R₀
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let ns' : ℕ → ℝ := fun k => ns (k + N)
    have hns'_ge (k : ℕ) : R₀ ≤ ns' k := hN (k + N) (Nat.le_add_left N k)
    have hf_m_t : Measurable (fun z => f (t.1, z)) := hf_m.comp measurable_prodMk_left
    have hmarg_orig := density_marginal_properties (μ := μ_X) (κ := stdGaussian V)
      hf_m_t (fun z => hf0 (t.1, z)) (hf_int t.1).2.1
    let q_orig : V → ℝ := fun x => ∫ v, f (t.1, (x, v)) ∂(stdGaussian V)
    have hνt_f : (ν t : Measure P) =
        (μ_X.prod (stdGaussian V)).withDensity (fun z => ENNReal.ofReal (f (t.1, z))) := by
      simpa [probabilityCurveKernel_of_mem hT ν t.2] using (hf_int t.1).2.2
    have hνt_fst : (ν t : Measure P).fst =
        μ_X.withDensity (fun x => ENNReal.ofReal (q_orig x)) := by
      rw [hνt_f]; exact hmarg_orig.2.2.2
    have hfin_orig_t : klDiv (ν t : Measure P) (μ_X.prod (stdGaussian V)) ≠ ⊤ := (hM0 t).1
    have hfin_fst : klDiv (μ_X.withDensity (fun x => ENNReal.ofReal (q_orig x))) μ_X ≠ ⊤ := by
      rw [← hνt_fst]
      have hle : klDiv ((ν t : Measure P).fst) μ_X ≤ klDiv (ν t : Measure P) (μ_X.prod (stdGaussian V)) := by
        simpa [Measure.fst] using
          (klDiv_marginal_and_conditional_le (ν := (ν t : Measure P))
            (μ := μ_X) (κ := stdGaussian V)).1
      exact (hle.trans_lt hfin_orig_t.lt_top).ne
    have htend_L1 : Tendsto (fun k => ∫ x, ‖qR (ns' k) t x - q_orig x‖ ∂μ_X) atTop (𝓝 0) := by
      have hle_total (k : ℕ) :
          (∫ x, ‖qR (ns' k) t x - q_orig x‖ ∂μ_X) ≤ ∫ z, |ρR (ns' k) (t.1, z) - ρ (t.1, z)| := by
        have hgi := (hgR_p (ns' k) (hns'_ge k) t).2.1
        have hqi := (hqR_p (ns' k) (hns'_ge k) t).2.1
        have hfi := (hf_int t.1).1
        have hsub_i : Integrable (fun z => gR (ns' k) t z - f (t.1, z)) (μ_X.prod (stdGaussian V)) :=
          hgi.sub hfi
        have hq_i : Integrable (fun x => ‖qR (ns' k) t x - q_orig x‖) μ_X :=
          (hqi.sub hmarg_orig.1).norm
        have hpw_x : ∀ᵐ x ∂μ_X, ‖qR (ns' k) t x - q_orig x‖ ≤
            ∫ v, ‖gR (ns' k) t (x, v) - f (t.1, (x, v))‖ ∂(stdGaussian V) := by
          filter_upwards [hgi.prod_right_ae, hfi.prod_right_ae] with x hgx hfx
          have hsub_int : ∫ v, (gR (ns' k) t (x, v) - f (t.1, (x, v))) ∂(stdGaussian V) =
              qR (ns' k) t x - q_orig x := by
            rw [integral_sub hgx hfx, hqR_def (ns' k) (hns'_ge k) t x]
          rw [← hsub_int]
          exact norm_integral_le_integral_norm _
        have h_prod : (∫ x, ∫ v, ‖gR (ns' k) t (x, v) - f (t.1, (x, v))‖ ∂(stdGaussian V) ∂μ_X) =
            ∫ z, |ρR (ns' k) (t.1, z) - ρ (t.1, z)| := by
          rw [← integral_prod _ hsub_i.norm]
          change (∫ z, ‖gR (ns' k) t z - f (t.1, z)‖ ∂(μ_X.prod (stdGaussian V))) = _
          rw [hμ_eq, integral_withDensity_eq_integral_toReal_smul₀ hw_m.ennreal_ofReal.aemeasurable
            (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only
          rw [ENNReal.toReal_ofReal (hw_pos z).le, smul_eq_mul, Real.norm_eq_abs,
            ← abs_of_pos (hw_pos z), ← abs_mul]
          congr 1
          rw [mul_sub, hρR_eq_wg (ns' k) (hns'_ge k) t z, hρ_eq (t.1, z)]
        exact (integral_mono_ae hq_i hsub_i.norm.integral_prod_left hpw_x).trans_eq h_prod
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (h_ev_L1_sub t ns hns N hns'_ge (ε / 2) (half_pos hε))
      refine ⟨K₀, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact ((hle_total k).trans (hK₀ k hk)).trans_lt (half_lt_self hε)
    have hkl := tendsto_klDiv_of_toL1_of_dominated (μ := μ_X) (C := 2) (by norm_num)
      hmarg_orig.1.aemeasurable (Eventually.of_forall hmarg_orig.2.1)
      hmarg_orig.2.2.1 hfin_fst
      (fun k => (hqR_p (ns' k) (hns'_ge k) t).2.1.aemeasurable)
      (fun k => Eventually.of_forall fun x => (hqR_p (ns' k) (hns'_ge k) t).1 x)
      (fun k => (hqR_p (ns' k) (hns'_ge k) t).2.2.1)
      (fun k => by
        filter_upwards [(hqR_p (ns' k) (hns'_ge k) t).2.2.2.2] with x hx
        exact hx.trans (mul_le_mul_of_nonneg_right (hpR_inv_le (ns' k) (hns'_ge k)) (hmarg_orig.2.1 x)))
      htend_L1
    have hkl_shift : Tendsto (fun k => (klDiv ((νR (ns' k) t : Measure P).fst) μ_X).toReal)
        atTop (𝓝 (klDiv ((ν t : Measure P).fst) μ_X).toReal) := by
      have h_eq1 (k : ℕ) : (νR (ns' k) t : Measure P).fst =
          μ_X.withDensity (fun x => ENNReal.ofReal (qR (ns' k) t x)) :=
        (hqR_p (ns' k) (hns'_ge k) t).2.2.2.1
      have hkl2 : Tendsto (fun k => (klDiv (μ_X.withDensity (fun x => ENNReal.ofReal (qR (ns' k) t x))) μ_X).toReal)
          atTop (𝓝 (klDiv (μ_X.withDensity (fun x => ENNReal.ofReal (q_orig x))) μ_X).toReal) := hkl.2
      simpa only [← hνt_fst, ← h_eq1] using hkl2
    exact (tendsto_add_atTop_iff_nat N).mp hkl_shift
  refine ⟨h_pw_ent, h_pw_marg, ?_, ?_⟩
  · apply tendsto_of_seq_tendsto
    intro ns hns
    have hev : ∀ᶠ n in atTop, R₀ ≤ ns n := (tendsto_atTop.mp hns) R₀
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let ns' : ℕ → ℝ := fun k => ns (k + N)
    have hns'_ge (k : ℕ) : R₀ ≤ ns' k := hN (k + N) (Nat.le_add_left N k)
    have h_meas_orig : Measurable (fun t : ℝ =>
        (klDiv (ν (projIcc 0 T hT t) : Measure P) (μ_X.prod (stdGaussian V))).toReal) := by
      have h_eq (t : ℝ) : (klDiv (ν (projIcc 0 T hT t) : Measure P) (μ_X.prod (stdGaussian V))) =
          ∫⁻ z, ENNReal.ofReal (klFun (f ((projIcc 0 T hT t).1, z))) ∂(μ_X.prod (stdGaussian V)) := by
        let s := projIcc 0 T hT t
        have hνs : (ν s : Measure P) =
            (μ_X.prod (stdGaussian V)).withDensity (fun z => ENNReal.ofReal (f (s.1, z))) := by
          simpa [probabilityCurveKernel_of_mem hT ν s.2] using (hf_int s.1).2.2
        have hm_s : AEMeasurable (fun z : P => f (s.1, z)) (μ_X.prod (stdGaussian V)) :=
          (hf_m.comp measurable_prodMk_left).aemeasurable
        rw [hνs, klDiv_withDensity_ofReal_eq_lintegral_klFun
          hm_s (Eventually.of_forall fun z => hf0 (s.1, z)) (hf_int s.1).2.1]
      simp_rw [h_eq]
      have hm_fun : Measurable (fun p : Z => ENNReal.ofReal (klFun (f ((projIcc 0 T hT p.1).1, p.2)))) := by
        refine Measurable.ennreal_ofReal (continuous_klFun.measurable.comp (hf_m.comp ?_))
        exact (measurable_subtype_coe.comp (continuous_projIcc.measurable.comp measurable_fst)).prodMk
          measurable_snd
      exact hm_fun.lintegral_prod_right'.ennreal_toReal
    have h_meas_R (R : ℝ) (hR : R₀ ≤ R) :
        Measurable (fun t : ℝ =>
          (klDiv (νR R (projIcc 0 T hT t) : Measure P) (μ_X.prod (stdGaussian V))).toReal) := by
      have h_eq (t : ℝ) :
          (klDiv (νR R (projIcc 0 T hT t) : Measure P) (μ_X.prod (stdGaussian V))) =
          ∫⁻ z, ENNReal.ofReal (klFun (gR R (projIcc 0 T hT t) z)) ∂(μ_X.prod (stdGaussian V)) := by
        let s := projIcc 0 T hT t
        have hgR_s := hgR_p R hR s
        rw [hgR_s.2.2.2.1, klDiv_withDensity_ofReal_eq_lintegral_klFun
          (hgR_meas_t R hR s).aemeasurable (Eventually.of_forall hgR_s.1) hgR_s.2.2.1]
      simp_rw [h_eq]
      exact (continuous_klFun.measurable.comp (hgR_meas_joint R hR)).ennreal_ofReal.lintegral_prod_right'.ennreal_toReal
    have htend_shift : Tendsto (fun k => ∫ t in Ioo 0 T,
        |(klDiv (νR (ns' k) (projIcc 0 T hT t) : Measure P) (μ_X.prod (stdGaussian V))).toReal -
          (klDiv (ν (projIcc 0 T hT t) : Measure P) (μ_X.prod (stdGaussian V))).toReal|) atTop (𝓝 0) :=
      tendsto_l1_abs_sub_of_pw T (M_ent + M0)
        (fun k t => (klDiv (νR (ns' k) (projIcc 0 T hT t) : Measure P) (μ_X.prod (stdGaussian V))).toReal)
        (fun t => (klDiv (ν (projIcc 0 T hT t) : Measure P) (μ_X.prod (stdGaussian V))).toReal)
        (fun k => h_meas_R (ns' k) (hns'_ge k)) h_meas_orig
        (fun k t => by
          have h1b := (hent_R (ns' k) (hns'_ge k) (projIcc 0 T hT t)).2.1
          have h2b := (hM0 (projIcc 0 T hT t)).2
          exact (abs_sub _ _).trans (add_le_add
            (by rwa [abs_of_nonneg ENNReal.toReal_nonneg])
            (by rwa [abs_of_nonneg ENNReal.toReal_nonneg])))
        (fun t => (h_pw_ent (projIcc 0 T hT t)).comp (hns.comp (tendsto_add_atTop_nat N)))
    exact (tendsto_add_atTop_iff_nat N).mp htend_shift
  · apply tendsto_of_seq_tendsto
    intro ns hns
    have hev : ∀ᶠ n in atTop, R₀ ≤ ns n := (tendsto_atTop.mp hns) R₀
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let ns' : ℕ → ℝ := fun k => ns (k + N)
    have hns'_ge (k : ℕ) : R₀ ≤ ns' k := hN (k + N) (Nat.le_add_left N k)
    have h_meas_orig : Measurable (fun t : ℝ =>
        (klDiv ((ν (projIcc 0 T hT t) : Measure P).fst) μ_X).toReal) := by
      let q_fun : ℝ × V → ℝ := fun p =>
        (∫⁻ v, ENNReal.ofReal (f ((projIcc 0 T hT p.1).1, (p.2, v))) ∂(stdGaussian V)).toReal
      have hqm : Measurable q_fun := by
        have hm_in : Measurable (fun p : (ℝ × V) × V =>
            ENNReal.ofReal (f ((projIcc 0 T hT p.1.1).1, (p.1.2, p.2)))) := by
          refine Measurable.ennreal_ofReal (hf_m.comp ?_)
          exact (measurable_subtype_coe.comp (continuous_projIcc.measurable.comp
            (measurable_fst.comp measurable_fst))).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
        exact hm_in.lintegral_prod_right'.ennreal_toReal
      have h_eq (t : ℝ) : (klDiv ((ν (projIcc 0 T hT t) : Measure P).fst) μ_X) =
          ∫⁻ x, ENNReal.ofReal (klFun (q_fun (t, x))) ∂μ_X := by
        let s := projIcc 0 T hT t
        have hmarg := density_marginal_properties (μ := μ_X) (κ := stdGaussian V)
          (hf_m.comp measurable_prodMk_left) (fun z => hf0 (s.1, z))
          (hf_int s.1).2.1
        have hνs : (ν s : Measure P) =
            (μ_X.prod (stdGaussian V)).withDensity (fun z => ENNReal.ofReal (f (s.1, z))) := by
          simpa [probabilityCurveKernel_of_mem hT ν s.2] using (hf_int s.1).2.2
        have hq_ae : ∀ᵐ x ∂μ_X, q_fun (t, x) = ∫ v, f (s.1, (x, v)) ∂(stdGaussian V) := by
          filter_upwards [(hf_int s.1).1.prod_right_ae] with x hx
          dsimp only [q_fun]
          rw [← ofReal_integral_eq_lintegral_ofReal hx (Eventually.of_forall fun v => hf0 (s.1, (x, v))),
            ENNReal.toReal_ofReal (integral_nonneg fun v => hf0 (s.1, (x, v)))]
        have hfst_wd : (ν s : Measure P).fst =
            μ_X.withDensity (fun x => ENNReal.ofReal (q_fun (t, x))) := by
          have hmrg_w := hmarg.2.2.2
          dsimp only [Function.comp_def] at hmrg_w
          rw [hνs, hmrg_w]
          exact withDensity_congr_ae (Eventually.mono hq_ae fun x hx => by dsimp only; rw [← hx])
        have hq_mass : ∫ x, q_fun (t, x) ∂μ_X = 1 :=
          (integral_congr_ae hq_ae).trans hmarg.2.2.1
        have hm_q : AEMeasurable (fun x : V => q_fun (t, x)) μ_X :=
          (hqm.comp measurable_prodMk_left).aemeasurable
        rw [hfst_wd, klDiv_withDensity_ofReal_eq_lintegral_klFun
          hm_q (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hq_mass]
      simp_rw [h_eq]
      exact (continuous_klFun.measurable.comp hqm).ennreal_ofReal.lintegral_prod_right'.ennreal_toReal
    have h_meas_R (R : ℝ) (hR : R₀ ≤ R) :
        Measurable (fun t : ℝ => (klDiv ((νR R (projIcc 0 T hT t) : Measure P).fst) μ_X).toReal) := by
      let q_fun : ℝ × V → ℝ := fun p =>
        (∫⁻ v, ENNReal.ofReal (gR R (projIcc 0 T hT p.1) (p.2, v)) ∂(stdGaussian V)).toReal
      have hqm : Measurable q_fun := by
        have hm_in : Measurable (fun p : (ℝ × V) × V =>
            ENNReal.ofReal (gR R (projIcc 0 T hT p.1.1) (p.1.2, p.2))) :=
          ((hgR_meas_joint R hR).comp
            ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).ennreal_ofReal
        exact hm_in.lintegral_prod_right'.ennreal_toReal
      have h_eq (t : ℝ) : (klDiv ((νR R (projIcc 0 T hT t) : Measure P).fst) μ_X) =
          ∫⁻ x, ENNReal.ofReal (klFun (q_fun (t, x))) ∂μ_X := by
        let s := projIcc 0 T hT t
        have hgR_s := hgR_p R hR s
        have hqR_s := hqR_p R hR s
        have hq_ae : ∀ᵐ x ∂μ_X, q_fun (t, x) = qR R s x := by
          filter_upwards [hgR_s.2.1.prod_right_ae] with x hx
          dsimp only [q_fun]
          rw [hqR_def R hR s x,
            ← ofReal_integral_eq_lintegral_ofReal hx (Eventually.of_forall fun _ => hgR_s.1 _),
            ENNReal.toReal_ofReal (integral_nonneg fun _ => hgR_s.1 _)]
        have hfst_wd : (νR R s : Measure P).fst =
            μ_X.withDensity (fun x => ENNReal.ofReal (q_fun (t, x))) := by
          rw [hqR_s.2.2.2.1]
          exact withDensity_congr_ae (Eventually.mono hq_ae fun x hx => by dsimp only; rw [← hx])
        have hq_mass : ∫ x, q_fun (t, x) ∂μ_X = 1 :=
          (integral_congr_ae hq_ae).trans hqR_s.2.2.1
        have hm_q : AEMeasurable (fun x : V => q_fun (t, x)) μ_X :=
          (hqm.comp measurable_prodMk_left).aemeasurable
        rw [hfst_wd, klDiv_withDensity_ofReal_eq_lintegral_klFun
          hm_q (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hq_mass]
      simp_rw [h_eq]
      exact (continuous_klFun.measurable.comp hqm).ennreal_ofReal.lintegral_prod_right'.ennreal_toReal
    have htend_shift : Tendsto (fun k => ∫ t in Ioo 0 T,
        |(klDiv ((νR (ns' k) (projIcc 0 T hT t) : Measure P).fst) μ_X).toReal -
          (klDiv ((ν (projIcc 0 T hT t) : Measure P).fst) μ_X).toReal|) atTop (𝓝 0) :=
      tendsto_l1_abs_sub_of_pw T (M_ent + M0)
        (fun k t => (klDiv ((νR (ns' k) (projIcc 0 T hT t) : Measure P).fst) μ_X).toReal)
        (fun t => (klDiv ((ν (projIcc 0 T hT t) : Measure P).fst) μ_X).toReal)
        (fun k => h_meas_R (ns' k) (hns'_ge k)) h_meas_orig
        (fun k t => by
          have h1b := (hent_R (ns' k) (hns'_ge k) (projIcc 0 T hT t)).2.2.2
          have hle_m : klDiv ((ν (projIcc 0 T hT t) : Measure P).fst) μ_X ≤
              klDiv (ν (projIcc 0 T hT t) : Measure P) (μ_X.prod (stdGaussian V)) := by
            simpa [Measure.fst] using
              (klDiv_marginal_and_conditional_le (ν := (ν (projIcc 0 T hT t) : Measure P))
                (μ := μ_X) (κ := stdGaussian V)).1
          have h2b : (klDiv ((ν (projIcc 0 T hT t) : Measure P).fst) μ_X).toReal ≤ M0 :=
            (ENNReal.toReal_mono (hM0 (projIcc 0 T hT t)).1 hle_m).trans (hM0 (projIcc 0 T hT t)).2
          exact (abs_sub _ _).trans (add_le_add
            (by rwa [abs_of_nonneg ENNReal.toReal_nonneg])
            (by rwa [abs_of_nonneg ENNReal.toReal_nonneg])))
        (fun t => (h_pw_marg (projIcc 0 T hT t)).comp (hns.comp (tendsto_add_atTop_nat N)))
    exact (tendsto_add_atTop_iff_nat N).mp htend_shift

open Classical in
/-- Step 1 of Theorem A.7 (`thm:recovery`): restriction of the superposition
path measure `Q` to bounded trajectories `pathBall d hT R` produces compactly
supported controlled curves with uniform weighted `L¹` and `W₂` convergence,
action convergence, current `L¹` convergence, and pointwise and `L¹(0, T)` total
and spatial marginal entropy convergence as `R → ∞`. -/
theorem controlled_path_restriction
    (T : ℝ) (hT : 0 ≤ T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (K : ℝ)
    (hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v)
    (c C₀ : ℝ) (hc : 0 ≤ c)
    (hE : ∀ z : P, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2) :
    let μ_X : Measure V := volume.withDensity (fun x : V => ENNReal.ofReal
      (Real.exp (-U x) / (∫ y, Real.exp (-U y))))
    let μ : Measure P := μ_X.prod (stdGaussian V)
    ∀ (_hμ2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂μ) < ⊤)
      (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
      (_hg0 : ∀ s, ∀ᵐ z ∂μ, 0 ≤ g s z)
      (_hmass : ∀ s, (∫ z, g s z ∂μ) = 1)
      (_hν : ∀ s, (ν s : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (g s z)))
      (_hinitial2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
        ∂(ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P)) < ⊤)
      (_hinitialEntropy : klDiv (ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P) μ < ⊤)
      (W : Z → V) (_hW : Measurable W)
      (_hcontrol : (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ
        ∂volume.restrict (Ioo 0 T)) < ⊤)
      (_hFisher : (∫⁻ t,
        4 * ⨅ (G : P → V)
          (_ : LocallyIntegrableOn (fun z => Real.sqrt (g (projIcc 0 T hT t) z)) (⊤ : Opens P) volume ∧
            LocallyIntegrableOn G (⊤ : Opens P) volume ∧
            ∀ (φ : 𝓓((⊤ : Opens P), ℝ)) (v : V),
              (∫ z in (⊤ : Opens P), Real.sqrt (g (projIcc 0 T hT t) z) * fderiv ℝ φ z (0, v)) =
                -(∫ z in (⊤ : Opens P), φ z * inner ℝ (G z) v)),
          ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ 2) ∂μ
        ∂volume.restrict (Ioo 0 T)) < ⊤),
    let κ : Kernel ℝ P := probabilityCurveKernel hT ν
    let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) *
        (((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹ *
          Real.exp (-(‖z.2‖ ^ 2) / 2))
    let ρ : Z → ℝ := fun p => w p.2 * f p
    let F : Z → V := fun p => w p.2 • W p
    let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    let J : Z → Z := fun p => (ρ p, (ρ p • p.2.2, -ρ p • gradient U p.2.1 + F p))
    (LocallyIntegrableOn J Ω volume ∧ ∀ φ : 𝓓(Ω, ℝ), (∫ p in Ω, fderiv ℝ φ p (J p)) = 0) →
    ∃ R₀ ≥ (0 : ℝ), ∃ M_ent ≥ (0 : ℝ),
      ∃ (νR : ℝ → C(Icc 0 T, ProbabilityMeasure P))
        (gR : ℝ → Icc 0 T → P → ℝ) (qR : ℝ → Icc 0 T → V → ℝ)
        (ρR : ℝ → Z → ℝ) (FR : ℝ → Z → V),
      (∀ R ≥ R₀,
        (∀ t, (∀ z, 0 ≤ gR R t z) ∧ Integrable (gR R t) μ ∧ (∫ z, gR R t z ∂μ) = 1 ∧
          (νR R t : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (gR R t z))) ∧
        (∀ t, (∀ x, 0 ≤ qR R t x) ∧ Integrable (qR R t) μ_X ∧ (∫ x, qR R t x ∂μ_X) = 1 ∧
          (νR R t : Measure P).fst = μ_X.withDensity (fun x => ENNReal.ofReal (qR R t x))) ∧
        (Measurable (ρR R) ∧ Measurable (FR R) ∧
          (∀ p, 0 ≤ ρR R p) ∧ (∀ p, ρR R p = 0 → FR R p = 0) ∧
          (∀ p, p.2 ∉ Metric.closedBall (0 : P) R → ρR R p = 0 ∧ FR R p = 0) ∧
          (∀ t : Icc 0 T, (νR R t : Measure P) (Metric.closedBall (0 : P) R)ᶜ = 0 ∧
            (νR R t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρR R (t.1, z))))) ∧
        (∀ t : Icc 0 T, Tendsto (fun s => wasserstein 2 ((νR R s).map (WithLp.toLp 2))
          ((νR R t).map (WithLp.toLp 2))) (𝓝 t) (𝓝 0)) ∧
        HasWeakDivergenceZero Ω volume
          (fun p => (ρR R p, (ρR R p • p.2.2, -(ρR R p • gradient U p.2.1) + FR R p))) ∧
        ((∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖FR R p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR R p)) < ⊤) ∧
        (∀ t : Icc 0 T, klDiv (νR R t : Measure P) μ ≠ ⊤ ∧
          (klDiv (νR R t : Measure P) μ).toReal ≤ M_ent ∧
          klDiv ((νR R t : Measure P).fst) μ_X ≠ ⊤ ∧
          (klDiv ((νR R t : Measure P).fst) μ_X).toReal ≤ M_ent)) ∧
      (∀ ε > 0, ∀ᶠ R in atTop, ∀ t : Icc 0 T,
        wasserstein 2 ((νR R t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2)) ≤
          ENNReal.ofReal ε) ∧
      (∀ ε > 0, ∀ᶠ R in atTop, ∀ t : Icc 0 T,
        ∫ z, (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * |ρR R (t.1, z) - ρ (t.1, z)| ≤ ε) ∧
      Tendsto (fun R => (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖FR R p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR R p)).toReal) atTop
        (𝓝 (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)).toReal) ∧
      Tendsto (fun R => ∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖FR R p - F p‖) atTop (𝓝 0) ∧
      (∀ t : Icc 0 T, Tendsto (fun R => (klDiv (νR R t : Measure P) μ).toReal)
        atTop (𝓝 (klDiv (ν t : Measure P) μ).toReal)) ∧
      (∀ t : Icc 0 T, Tendsto (fun R => (klDiv ((νR R t : Measure P).fst) μ_X).toReal)
        atTop (𝓝 (klDiv ((ν t : Measure P).fst) μ_X).toReal)) ∧
      Tendsto (fun R => ∫ t in Ioo 0 T, |(klDiv (νR R (projIcc 0 T hT t) : Measure P) μ).toReal -
        (klDiv (ν (projIcc 0 T hT t) : Measure P) μ).toReal|) atTop (𝓝 0) ∧
      Tendsto (fun R => ∫ t in Ioo 0 T, |(klDiv ((νR R (projIcc 0 T hT t) : Measure P).fst) μ_X).toReal -
        (klDiv ((ν (projIcc 0 T hT t) : Measure P).fst) μ_X).toReal|) atTop (𝓝 0) := by
  intro μ_X μ hμ2 ν g hg0 hmass hν hinitial2 hinitialEntropy W hW hcontrol hFisher
    κ f w ρ F Ω J hweak
  obtain ⟨_, _, A, hA, hFA, hA_energy, Q, hQ_marg, hQ_char, _, hQ_sup_fin⟩ :=
    superposition_from_original_gibbs_curve T hT U hU hZ K hHessian c C₀ hc hE
      hμ2 ν g hg0 hmass hν hinitial2 hinitialEntropy W hW hcontrol hweak
  obtain ⟨_, _, _, _, _, _, hKL_fin, hKL_AC, _⟩ :=
    SpaceTimeHWI.Paper.entropy_chain_rule T hT U hU hZ K hHessian
      hμ2 ν g hg0 hmass hν hinitial2 hinitialEntropy W hW hcontrol hFisher hweak
  have : IsProbabilityMeasure μ_X := by
    refine ⟨?_⟩
    have hpos_Z : 0 < ∫ y : V, Real.exp (-U y) := integral_exp_pos hZ
    have hdens_int : Integrable (fun x : V => Real.exp (-U x) / ∫ y, Real.exp (-U y)) volume :=
      hZ.div_const _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hdens_int
        (Eventually.of_forall fun x => div_nonneg (Real.exp_pos _).le hpos_Z.le),
      integral_div, div_self hpos_Z.ne', ENNReal.ofReal_one]
  have hw_cont : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hw_m : Measurable w := hw_cont.measurable
  have hw_pos : ∀ z : P, 0 < w z := gibbs_phase_density_pos U hZ
  have hμ_eq : μ = volume.withDensity (fun z : P => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hKL_bdd : ∃ M0 ≥ (0 : ℝ), ∀ t : Icc 0 T,
      klDiv (ν t : Measure P) μ ≠ ⊤ ∧ (klDiv (ν t : Measure P) μ).toReal ≤ M0 := by
    have hcont : ContinuousOn (fun t : ℝ => (klDiv (ν (projIcc 0 T hT t) : Measure P) μ).toReal)
        (Icc 0 T) := by
      simpa only [uIcc_of_le hT] using hKL_AC.continuousOn
    obtain ⟨M0, hM0⟩ := isCompact_Icc.bddAbove_image hcont
    refine ⟨max M0 0, le_max_right _ _, fun t => ?_⟩
    have ht_eq : projIcc 0 T hT t.1 = t := by ext; simp [projIcc_of_mem hT t.2]
    have hlt : klDiv (ν t : Measure P) μ < ⊤ := by
      have h0 := hKL_fin t.1 t.2
      rwa [ht_eq] at h0
    refine ⟨hlt.ne, ?_⟩
    exact (hM0 ⟨t.1, t.2, by simp [ht_eq]⟩).trans (le_max_left _ _)
  obtain ⟨M0, _, hM0⟩ := hKL_bdd
  have htend_ball := tendsto_measure_pathBall hT Q
  obtain ⟨R_pre, hR_pre⟩ := eventually_atTop.mp
    ((tendsto_order.mp htend_ball).1 ((1 / 2 : ℝ≥0∞)) (by norm_num))
  let R₀ : ℝ := max R_pre 1
  have hR₀_nn : 0 ≤ R₀ := le_trans zero_le_one (le_max_right _ _)
  have hhalf (R : ℝ) (hR : R₀ ≤ R) : (1 / 2 : ℝ≥0∞) < (Q : Measure _) (pathBall d hT R) :=
    hR_pre R (le_trans (le_max_left _ _) hR)
  have hne (R : ℝ) (hR : R₀ ≤ R) : (Q : Measure _) (pathBall d hT R) ≠ 0 := by
    intro hz; have := hhalf R hR; rw [hz] at this; norm_num at this
  let QR : ℝ → ProbabilityMeasure C(Icc 0 T, P) := fun R =>
    if hR : R₀ ≤ R then condPathProb hT Q R (hne R hR) else Q
  let νR : ℝ → C(Icc 0 T, ProbabilityMeasure P) := fun R =>
    ⟨fun t => (QR R).map (fun γ => γ t), continuous_eval_law hT (QR R)⟩
  let f_raw : ℝ → Z → ℝ := fun R p =>
    ((probabilityCurveKernel hT (νR R)).rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
  let gR : ℝ → Icc 0 T → P → ℝ := fun R t z =>
    if z ∈ Metric.closedBall (0 : P) R then f_raw R (t.1, z) else 0
  let g_ext : ℝ → Z → ℝ := fun R p =>
    if p.2 ∈ Metric.closedBall (0 : P) R then f_raw R p else 0
  let qR : ℝ → Icc 0 T → V → ℝ := fun R t x =>
    ∫ v, gR R t (x, v) ∂(stdGaussian V)
  let ρR : ℝ → Z → ℝ := fun R p => w p.2 * g_ext R p
  let FR : ℝ → Z → V := fun R p => ρR R p • A p
  let M_ent : ℝ := 2 * (M0 + 1 + Real.exp (-1)) + 2 * Real.log 2 + 1
  have hM_ent_nn : 0 ≤ M_ent := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hexp : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
    have hM0_nn : 0 ≤ M0 := (ENNReal.toReal_nonneg).trans (hM0 ⟨0, le_rfl, hT⟩).2
    linarith
  have hf_orig := narrow_curve_joint_density hT ν μ g hg0 hmass hν
  have hf_orig_m : Measurable f :=
    Probability.measurable_toReal_kernel_rnDeriv_const (probabilityCurveKernel hT ν) μ
  have hρ_m : Measurable ρ := (hw_m.comp measurable_snd).mul hf_orig_m
  have hρ_0 (p : Z) : 0 ≤ ρ p := mul_nonneg (hw_pos p.2).le (hf_orig.2.1 p)
  have hρ_vol (t : Icc 0 T) :
      (ν t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ (t.1, z))) := by
    have hνt_f : (ν t : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (f (t.1, z))) := by
      simpa [probabilityCurveKernel_of_mem hT ν t.2] using (hf_orig.2.2.1 t.1).2.2.symm
    rw [hνt_f, hμ_eq]
    exact withDensity_mul_of_pos volume hw_m (fun z => (hw_pos z).le)
      (hf_orig_m.comp measurable_prodMk_left)
  have hocc_orig_wd : occupationMeasure hT ν =
      ((volume.restrict (Ioo 0 T)).prod volume).withDensity (fun p => ENNReal.ofReal (ρ p)) :=
    occupationMeasure_eq_withDensity_prod_of_aemeasurable hT ν volume hρ_m.aemeasurable hρ_vol
  have hact_orig_eq : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)) =
      ∫⁻ p, ENNReal.ofReal (‖A p‖ ^ 2) ∂occupationMeasure hT ν := by
    let τ : Measure ℝ := volume.restrict (Ioo 0 T)
    have hΩ_eq : (volume : Measure Z).restrict Ω = τ.prod volume := by
      change (volume : Measure Z).restrict (Ioo 0 T ×ˢ (univ : Set P)) = _
      rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
    rw [hocc_orig_wd, lintegral_withDensity_eq_lintegral_mul _ hρ_m.ennreal_ofReal
      ((hA.norm.pow_const 2).ennreal_ofReal)]
    change (∫⁻ p in Ω, (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)) = _
    rw [hΩ_eq]
    refine lintegral_congr_ae ?_
    filter_upwards [hFA] with p hp
    dsimp only [Pi.mul_apply, Function.comp_def]
    rw [show F p = ρ p • A p from hp.symm, action_ratio_smul_eq (hρ_0 p) (A p)]
  have hact_orig_fin : (∫⁻ p, ENNReal.ofReal (‖A p‖ ^ 2) ∂occupationMeasure hT ν) < ⊤ := by
    rw [lintegral_occupationMeasure hT ν ((hA.norm.pow_const 2).ennreal_ofReal)]
    have h_eq : (∫⁻ t in Ioo 0 T, ∫⁻ z, ENNReal.ofReal (‖A (t, z)‖ ^ 2)
        ∂probabilityCurveKernel hT ν t) =
        ∫⁻ t in Ioo 0 T, ∫⁻ z, ENNReal.ofReal (‖A (t, z)‖ ^ 2)
          ∂(ν (projIcc 0 T hT t) : Measure P) := rfl
    rw [h_eq, hA_energy]
    exact hcontrol
  have hR_props (R : ℝ) (hR : R₀ ≤ R) :=
    restricted_per_R_properties hT U hU μ_X μ rfl w hw_m hw_pos hμ_eq ν f hf_orig_m
      hf_orig.2.1 hf_orig.2.2.1 ρ rfl F A hA (Filter.EventuallyEq.symm hFA) Q hQ_marg hQ_char
      hact_orig_fin J rfl hweak.1 M0 hM0 R (le_trans hR₀_nn hR) (hhalf R hR) (hne R hR)
  -- Helper rewrites linking `QR R` / `νR R` with `condPathProb`
  have hQR_eq (R : ℝ) (hR : R₀ ≤ R) : QR R = condPathProb hT Q R (hne R hR) := by
    dsimp [QR]; split_ifs; rfl
  have hνR_eq (R : ℝ) (hR : R₀ ≤ R) :
      νR R = ⟨fun t => (condPathProb hT Q R (hne R hR)).map (fun γ => γ t),
        continuous_eval_law hT (condPathProb hT Q R (hne R hR))⟩ := by
    ext1 t; dsimp [νR]; rw [hQR_eq R hR]
  have hgR_eq (R : ℝ) (hR : R₀ ≤ R) (t : Icc 0 T) :
      gR R t = fun z => if z ∈ Metric.closedBall (0 : P) R then
        ((probabilityCurveKernel hT ⟨fun s => (condPathProb hT Q R (hne R hR)).map (fun γ => γ s),
          continuous_eval_law hT (condPathProb hT Q R (hne R hR))⟩).rnDeriv
          (Kernel.const ℝ μ) t.1 z).toReal else 0 := by
    dsimp only [gR, f_raw]; rw [hνR_eq R hR]
  have hqR_eq (R : ℝ) (hR : R₀ ≤ R) (t : Icc 0 T) :
      qR R t = fun x => ∫ v, (if (x, v) ∈ Metric.closedBall (0 : P) R then
        ((probabilityCurveKernel hT ⟨fun s => (condPathProb hT Q R (hne R hR)).map (fun γ => γ s),
          continuous_eval_law hT (condPathProb hT Q R (hne R hR))⟩).rnDeriv
          (Kernel.const ℝ μ) t.1 (x, v)).toReal else 0) ∂(stdGaussian V) := by
    dsimp only [qR]; simp_rw [hgR_eq R hR t]
  have hρR_eq (R : ℝ) (hR : R₀ ≤ R) :
      ρR R = fun p => w p.2 * if p.2 ∈ Metric.closedBall (0 : P) R then
        ((probabilityCurveKernel hT ⟨fun s => (condPathProb hT Q R (hne R hR)).map (fun γ => γ s),
          continuous_eval_law hT (condPathProb hT Q R (hne R hR))⟩).rnDeriv
          (Kernel.const ℝ μ) p.1 p.2).toReal else 0 := by
    dsimp only [ρR, g_ext, f_raw]; rw [hνR_eq R hR]
  have hFR_eq (R : ℝ) (hR : R₀ ≤ R) :
      FR R = fun p => (w p.2 * if p.2 ∈ Metric.closedBall (0 : P) R then
        ((probabilityCurveKernel hT ⟨fun s => (condPathProb hT Q R (hne R hR)).map (fun γ => γ s),
          continuous_eval_law hT (condPathProb hT Q R (hne R hR))⟩).rnDeriv
          (Kernel.const ℝ μ) p.1 p.2).toReal else 0) • A p := by
    dsimp only [FR]; rw [hρR_eq R hR]
  have hQR_marg (R : ℝ) (hR : R₀ ≤ R) (t : Icc 0 T) :
      (condPathProb hT Q R (hne R hR)).map (fun γ => γ t) = νR R t := by
    rw [hνR_eq R hR]; rfl
  have hQR_eval (R : ℝ) (hR : R₀ ≤ R) (t : Icc 0 T) :
      (νR R t : Measure P) = ((condPathProb hT Q R (hne R hR)).map (fun γ => γ t) : Measure P) := by
    rw [hνR_eq R hR]; rfl
  have hρR_m_all (R : ℝ) (hR : R₀ ≤ R) : Measurable (ρR R) := by
    rw [hρR_eq R hR]; exact (hR_props R hR).2.2.2.2.2.2.1.1
  have hFR_m_all (R : ℝ) (hR : R₀ ≤ R) : Measurable (FR R) := by
    rw [hFR_eq R hR]; exact (hR_props R hR).2.2.2.2.2.2.1.2.1
  have hρR_0_all (R : ℝ) (hR : R₀ ≤ R) (p : Z) : 0 ≤ ρR R p := by
    rw [hρR_eq R hR]; exact (hR_props R hR).2.2.2.2.2.2.1.2.2.1 p
  have hνR_ball_all (R : ℝ) (hR : R₀ ≤ R) (t : Icc 0 T) :
      (νR R t : Measure P) (Metric.closedBall (0 : P) R)ᶜ = 0 := by
    rw [hνR_eq R hR]; exact (hR_props R hR).2.2.2.1 t
  have hρR_vol_all (R : ℝ) (hR : R₀ ≤ R) (t : Icc 0 T) :
      (νR R t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρR R (t.1, z))) := by
    rw [hνR_eq R hR, hρR_eq R hR]; exact (hR_props R hR).2.2.2.2.2.2.1.2.2.2.2.2 t
  have hwt := restricted_weighted_L1_and_W2 T hT ν Q hQ_marg hQ_sup_fin ρ hρ_m hρ_0 hρ_vol
    R₀ hhalf hne νR ρR hQR_eval hρR_m_all hρR_0_all hνR_ball_all hρR_vol_all
  have hact_cur := restricted_action_and_current_tendsto T hT ν Q hQ_marg A hA hact_orig_fin
    ρ hρ_m hρ_0 hocc_orig_wd F ((hw_m.comp measurable_snd).smul hW)
    hFA hact_orig_eq R₀ hhalf hne νR ρR FR
    hQR_marg hρR_m_all hFR_m_all hρR_0_all (fun _ _ _ => rfl) hρR_vol_all
    (fun R hR => by rw [hρR_eq R hR, hFR_eq R hR]; exact (hR_props R hR).2.2.2.2.2.2.2.2.2.2.2)
  have hent := restricted_entropy_convergence T hT μ_X μ rfl w hw_m hw_pos hμ_eq ν
    f hf_orig_m hf_orig.2.1
    (fun t => ⟨(hf_orig.2.2.1 t).1, (hf_orig.2.2.1 t).2.1, (hf_orig.2.2.1 t).2.2.symm⟩)
    ρ (fun _ => rfl) hρ_m hρ_0 hρ_vol
    M0 hM0 Q R₀ M_ent hhalf νR gR qR ρR
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl)
    hρR_m_all hρR_0_all hρR_vol_all
    (fun R hR t => by
      rw [hνR_eq R hR, hgR_eq R hR t]; exact (hR_props R hR).2.2.2.2.1 t)
    (fun R hR t => by
      rw [hνR_eq R hR, hqR_eq R hR t]; exact (hR_props R hR).2.2.2.2.2.1 t)
    (fun R hR t => by
      rw [hνR_eq R hR]; exact (hR_props R hR).2.2.2.2.2.2.2.2.2.2.1 t)
    hwt.1 hwt.2.1
  refine ⟨R₀, hR₀_nn, M_ent, hM_ent_nn, νR, gR, qR, ρR, FR, ?_,
    hwt.2.2, hwt.2.1, hact_cur.1, hact_cur.2, hent.1, hent.2.1, hent.2.2.1, hent.2.2.2⟩
  intro R hR
  obtain ⟨_, _, _, hνR_ball, hgR_p, hqR_p, hρF_p, hW2_p, hPDE_p, hact_p, hent_p, _⟩ :=
    hR_props R hR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; rw [hνR_eq R hR, hgR_eq R hR t]
    exact ⟨(hgR_p t).1, (hgR_p t).2.1, (hgR_p t).2.2.1, (hgR_p t).2.2.2.1⟩
  · intro t; rw [hνR_eq R hR, hqR_eq R hR t]
    exact ⟨(hqR_p t).1, (hqR_p t).2.1, (hqR_p t).2.2.1, (hqR_p t).2.2.2.1⟩
  · rw [hρR_eq R hR, hFR_eq R hR]
    refine ⟨hρF_p.1, hρF_p.2.1, hρF_p.2.2.1, hρF_p.2.2.2.1, hρF_p.2.2.2.2.1, fun t => ?_⟩
    rw [hνR_eq R hR]
    exact ⟨hνR_ball t, hρF_p.2.2.2.2.2 t⟩
  · rw [hνR_eq R hR]; exact hW2_p
  · rw [hρR_eq R hR, hFR_eq R hR]; exact hPDE_p
  · rw [hρR_eq R hR, hFR_eq R hR]; exact hact_p
  · intro t; rw [hνR_eq R hR]; exact hent_p t

end Restriction

end SpaceTimeHWI.Kinetic

end
