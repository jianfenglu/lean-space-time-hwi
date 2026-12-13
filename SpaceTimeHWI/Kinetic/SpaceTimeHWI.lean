/-
Li--Lu, arXiv:2611.04831v2, Theorem 4.5 (`thm:comparator-hwi`) and
Theorem 1.1 (`thm:main-hwi`): space-time HWI inequalities for controlled kinetic paths.
-/
module

public import SpaceTimeHWI.Kinetic.WeakComparison
public import SpaceTimeHWI.Kinetic.SpaceTimeEntropy
public import SpaceTimeHWI.Probability.ConditionalGaussianHWI
import SpaceTimeHWI.Algebra.Quadratic
import SpaceTimeHWI.Analysis.TimeCutoff
import SpaceTimeHWI.Kinetic.GibbsFisherCurve
import SpaceTimeHWI.Kinetic.GibbsJointFields
import SpaceTimeHWI.Probability.Gibbs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space-time HWI inequalities (Theorem 4.5 and Theorem 1.1)

This module proves the time-integrated space-time HWI inequalities of Li--Lu
(`arXiv:2611.04831v2`):

1. `integrated_comparison_of_distributional`: passing from the distributional
   derivative bound `-(∫ C * η') ≤ ∫ f * η` for nonnegative `η ∈ C_c^2(0, T)` to
   the endpoint difference `C T - C 0 ≤ ∫_{(0, T)} f`, using smooth compact
   approximate-step test functions built from `exists_uniform_time_cutoff`.
2. `abs_ctrl_le_sqrt_transportCost_mul_action`: pointwise-in-time and
   time-averaged Cauchy--Schwarz control bound `T⁻¹ ∫ C_ctrl ≤ W_{x,σ,T} √J_T`.
3. `avg_velocity_entropy_hwi_and_lsi`: disintegrated fiberwise conditional
   Gaussian HWI (`conditional_gaussian_hwi`) and LSI (`conditional_gaussian_lsi`)
   averaged over `(0, T)`.
4. `space_time_hwi_comparator` (**Theorem 4.5**, `thm:comparator-hwi`): space-time
   HWI relative to an arbitrary spatial comparison measure `σ ∈ P₂(ℝᵈ)` with
   finite entropy relative to `μ_X`.
5. `space_time_hwi` (**Theorem 1.1**, `thm:main-hwi`): equilibrium specialization
   `σ = μ_X` together with closed-time `W₂` continuity, finite closed-time
   entropy, and continuous Wasserstein current `C_{μ_X}(g_t)`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt Metric
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Algebra SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Transport
open SpaceTimeHWI.Paper
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology Distributions

namespace SpaceTimeHWI.Kinetic

set_option autoImplicit false

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

section Helpers

/-- Scalar Cauchy--Schwarz inequality for nonnegative `L²` functions on a finite measure space. -/
theorem integral_mul_le_sqrt_mul_sqrt_gen {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    {f g : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ ∧
      (∫ x : α, f x * g x ∂μ) ≤
        Real.sqrt (∫ x : α, f x ^ 2 ∂μ) * Real.sqrt (∫ x : α, g x ^ 2 ∂μ) := by
  have hint : Integrable (fun x => f x * g x) μ := by
    refine ((hf2.const_mul (1 / 2 : ℝ)).add (hg2.const_mul (1 / 2 : ℝ))).mono'
      (hfm.mul hgm) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf0 x) (hg0 x))]
    change f x * g x ≤ (1 / 2 : ℝ) * f x ^ 2 + (1 / 2 : ℝ) * g x ^ 2
    nlinarith [sq_nonneg (f x - g x)]
  refine ⟨hint, ?_⟩
  let A : ℝ := ∫ x : α, f x ^ 2 ∂μ
  let B : ℝ := ∫ x : α, g x ^ 2 ∂μ
  let C : ℝ := ∫ x : α, f x * g x ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg (f x)
  have hB0 : 0 ≤ B := integral_nonneg fun x => sq_nonneg (g x)
  have hC0 : 0 ≤ C := integral_nonneg fun x => mul_nonneg (hf0 x) (hg0 x)
  have hquad (a b : ℝ) : 0 ≤ a ^ 2 * A - 2 * a * b * C + b ^ 2 * B := by
    have hnn : 0 ≤ ∫ x : α, (a * f x - b * g x) ^ 2 ∂μ :=
      integral_nonneg fun x => sq_nonneg _
    have heq : (fun x : α => (a * f x - b * g x) ^ 2) =
        fun x : α => (a ^ 2 * f x ^ 2 - 2 * a * b * (f x * g x)) + b ^ 2 * g x ^ 2 := by
      funext x; ring
    have hi1 := hf2.const_mul (a ^ 2)
    have hi2 := hint.const_mul (2 * a * b)
    have hi3 := hg2.const_mul (b ^ 2)
    have hi12 : Integrable (fun x : α => a ^ 2 * f x ^ 2 - 2 * a * b * (f x * g x)) μ := hi1.sub hi2
    rw [heq, integral_add hi12 hi3, integral_sub hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul] at hnn
    exact hnn
  by_cases hA_pos : 0 < A
  · by_cases hB_pos : 0 < B
    · have h_expr := hquad (Real.sqrt B) (Real.sqrt A)
      rw [Real.sq_sqrt hB0, Real.sq_sqrt hA0] at h_expr
      have hp : 0 < Real.sqrt A * Real.sqrt B := mul_pos (Real.sqrt_pos.mpr hA_pos) (Real.sqrt_pos.mpr hB_pos)
      exact le_of_mul_le_mul_left (by nlinarith [Real.sq_sqrt hA0, Real.sq_sqrt hB0]) hp
    · have hB_eq : B = 0 := le_antisymm (not_lt.mp hB_pos) hB0
      have hC_eq : C = 0 := by
        by_contra hC_ne
        have hC_pos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hC_ne)
        have h_expr := hquad 1 ((A + 1) / (2 * C))
        rw [hB_eq, mul_zero, add_zero, one_pow, one_mul, mul_one] at h_expr
        have hmul : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by field_simp [hC_pos.ne']
        rw [hmul] at h_expr
        linarith
      change C ≤ Real.sqrt A * Real.sqrt B
      rw [hC_eq, hB_eq, Real.sqrt_zero, mul_zero]
  · have hA_eq : A = 0 := le_antisymm (not_lt.mp hA_pos) hA0
    have hC_eq : C = 0 := by
      by_contra hC_ne
      have hC_pos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hC_ne)
      have h_expr := hquad ((B + 1) / (2 * C)) 1
      rw [hA_eq, mul_zero, zero_sub, one_pow, one_mul, mul_one] at h_expr
      have hmul : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hC_pos.ne']
      rw [hmul] at h_expr
      linarith
    change C ≤ Real.sqrt A * Real.sqrt B
    rw [hC_eq, hA_eq, Real.sqrt_zero, zero_mul]

/-- Integrating a distributional derivative upper bound `-(∫ C * η') ≤ ∫ f * η` over `(0, T)`
gives `C T - C 0 ≤ ∫_{(0, T)} f` when `C` is continuous on `[0, T]` and `f ∈ L¹(0, T)`. -/
theorem integrated_comparison_of_distributional {T : ℝ} (hT : 0 < T)
    {C f : ℝ → ℝ} (hC_cont : ContinuousOn C (Icc 0 T))
    (hf_int : IntegrableOn f (Ioo 0 T) volume)
    (hdist : ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      (∀ t, 0 ≤ η t) → -(∫ t in Ioo 0 T, C t * deriv η t) ≤ ∫ t in Ioo 0 T, f t * η t) :
    C T - C 0 ≤ ∫ t in Ioo 0 T, f t := by
  obtain ⟨χ, _, _, hχ_cd, _, hχ_supp, hχ_nn, hχ_mass, hrescale⟩ := exists_uniform_time_cutoff
  let δ : ℕ → ℝ := fun n => T / (4 * ((n : ℝ) + 1))
  have hδ_pos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ_4 (n : ℕ) : 4 * δ n ≤ T := by
    dsimp [δ]
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  let ψL : ℕ → ℝ → ℝ := fun n t => timeRescale (δ n) χ (t - δ n)
  let ψR : ℕ → ℝ → ℝ := fun n t => timeRescale (δ n) χ (t - (T - 2 * δ n))
  let η : ℕ → ℝ → ℝ := fun n t => ∫ s in (0 : ℝ)..t, (ψL n s - ψR n s)
  have hψL_props (n : ℕ) := hrescale (δ n) (hδ_pos n)
  have hψR_props (n : ℕ) := hrescale (δ n) (hδ_pos n)
  have hψL_cd (n : ℕ) : ContDiff ℝ ∞ (ψL n) :=
    (hψL_props n).1.comp (contDiff_id.sub contDiff_const)
  have hψR_cd (n : ℕ) : ContDiff ℝ ∞ (ψR n) :=
    (hψR_props n).1.comp (contDiff_id.sub contDiff_const)
  have hψL_nn (n : ℕ) (t : ℝ) : 0 ≤ ψL n t := ((hψL_props n).2.2.2.1 (t - δ n)).1
  have hψR_nn (n : ℕ) (t : ℝ) : 0 ≤ ψR n t := ((hψR_props n).2.2.2.1 (t - (T - 2 * δ n))).1
  have hψL_supp (n : ℕ) : tsupport (ψL n) ⊆ Ioo (δ n) (2 * δ n) := by
    refine (tsupport_comp_subset_preimage (timeRescale (δ n) χ)
      (continuous_id.sub continuous_const)).trans fun t ht => ?_
    have h1 := (hψL_props n).2.2.1 ht
    change t - δ n ∈ Ioo 0 (δ n) at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hψR_supp (n : ℕ) : tsupport (ψR n) ⊆ Ioo (T - 2 * δ n) (T - δ n) := by
    refine (tsupport_comp_subset_preimage (timeRescale (δ n) χ)
      (continuous_id.sub continuous_const)).trans fun t ht => ?_
    have h1 := (hψR_props n).2.2.1 ht
    change t - (T - 2 * δ n) ∈ Ioo 0 (δ n) at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hψL_zero (n : ℕ) {t : ℝ} (ht : t ∉ Ioo (δ n) (2 * δ n)) : ψL n t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => ht (hψL_supp n h)
  have hψR_zero (n : ℕ) {t : ℝ} (ht : t ∉ Ioo (T - 2 * δ n) (T - δ n)) : ψR n t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => ht (hψR_supp n h)
  have hψL_int (n : ℕ) : Integrable (ψL n) := by
    simpa only [ψL, sub_eq_add_neg] using (hψL_props n).2.2.2.2.1.comp_sub_right (δ n)
  have hψR_int (n : ℕ) : Integrable (ψR n) := by
    simpa only [ψR, sub_eq_add_neg] using (hψR_props n).2.2.2.2.1.comp_sub_right (T - 2 * δ n)
  have hψL_mass (n : ℕ) : (∫ t : ℝ, ψL n t) = 1 := by
    have heq : (∫ t : ℝ, ψL n t) = ∫ t : ℝ, timeRescale (δ n) χ t :=
      integral_sub_right_eq_self (timeRescale (δ n) χ) (δ n)
    rw [heq]
    have hset : (∫ t : ℝ, timeRescale (δ n) χ t) = ∫ t in Ioo 0 (δ n), timeRescale (δ n) χ t := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
      exact image_eq_zero_of_notMem_tsupport fun h => ht ((hψL_props n).2.2.1 h)
    rw [hset]
    exact (hψL_props n).2.2.2.2.2.1
  have hψR_mass (n : ℕ) : (∫ t : ℝ, ψR n t) = 1 := by
    have heq : (∫ t : ℝ, ψR n t) = ∫ t : ℝ, timeRescale (δ n) χ t :=
      integral_sub_right_eq_self (timeRescale (δ n) χ) (T - 2 * δ n)
    rw [heq]
    have hset : (∫ t : ℝ, timeRescale (δ n) χ t) = ∫ t in Ioo 0 (δ n), timeRescale (δ n) χ t := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
      exact image_eq_zero_of_notMem_tsupport fun h => ht ((hψR_props n).2.2.1 h)
    rw [hset]
    exact (hψR_props n).2.2.2.2.2.1
  have hη_deriv (n : ℕ) (t : ℝ) : HasDerivAt (η n) (ψL n t - ψR n t) t := by
    have hcont : Continuous (fun s => ψL n s - ψR n s) :=
      (hψL_cd n).continuous.sub (hψR_cd n).continuous
    exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
  have hη_deriv_eq (n : ℕ) : deriv (η n) = fun t => ψL n t - ψR n t :=
    funext fun t => (hη_deriv n t).deriv
  have hη_cd2 (n : ℕ) : ContDiff ℝ 2 (η n) := by
    have hcd : ContDiff ℝ ∞ (η n) :=
      contDiff_infty_iff_deriv.mpr ⟨fun t => (hη_deriv n t).differentiableAt, by
        rw [hη_deriv_eq]; exact (hψL_cd n).sub (hψR_cd n)⟩
    exact hcd.of_le (by simp)
  have hη_val_hi (n : ℕ) {t : ℝ} (ht : T - δ n ≤ t) : η n t = 0 := by
    dsimp only [η]
    have hi_sub := (hψL_int n).sub (hψR_int n)
    have hsplit : (∫ s in (0 : ℝ)..t, ψL n s - ψR n s) =
        (∫ s : ℝ, ψL n s - ψR n s) := by
      have h0t : 0 ≤ t := by linarith [hδ_4 n]
      rw [intervalIntegral.integral_of_le h0t, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro s hs
      have h1 : s ∉ Ioo (δ n) (2 * δ n) := fun hm => hs ⟨by linarith [hm.1, hδ_pos n], by linarith [hm.2, hδ_4 n, ht]⟩
      have h2 : s ∉ Ioo (T - 2 * δ n) (T - δ n) := fun hm => hs ⟨by linarith [hm.1, hδ_4 n, hδ_pos n], by linarith [hm.2, ht]⟩
      rw [hψL_zero n h1, hψR_zero n h2, sub_zero]
    rw [hsplit, integral_sub (hψL_int n) (hψR_int n), hψL_mass n, hψR_mass n, sub_self]
  have hη_val_lo (n : ℕ) {t : ℝ} (ht : t ≤ δ n) : η n t = 0 := by
    dsimp only [η]
    have hz : ∀ s ∈ uIcc (0 : ℝ) t, ψL n s - ψR n s = 0 := by
      intro s hs
      have hs_le : s ≤ δ n :=
        (mem_uIcc.mp hs).elim (fun h => h.2.trans ht) (fun h => h.2.trans (hδ_pos n).le)
      by_cases hs_eq : s = δ n
      · rw [hs_eq]
        dsimp only [ψL, ψR]
        have hL0 : timeRescale (δ n) χ (δ n - δ n) = 0 := by
          rw [sub_self]
          exact image_eq_zero_of_notMem_tsupport fun h => ((hψL_props n).2.2.1 h).1.ne rfl
        have hR0 : timeRescale (δ n) χ (δ n - (T - 2 * δ n)) = 0 := by
          refine image_eq_zero_of_notMem_tsupport fun h => ?_
          have h1 := ((hψR_props n).2.2.1 h).1
          linarith [hδ_pos n, hδ_4 n]
        rw [hL0, hR0, sub_zero]
      · have hlt : s < δ n := lt_of_le_of_ne hs_le hs_eq
        rw [hψL_zero n (fun hm => hlt.not_ge hm.1.le),
          hψR_zero n (fun hm => by linarith [hm.1, hδ_4 n, hδ_pos n]), sub_zero]
    rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
  have hη_tsupp (n : ℕ) : tsupport (η n) ⊆ Ioo 0 T := by
    refine subset_trans (closure_minimal (fun t ht => ?_) (isClosed_Icc (a := δ n) (b := T - δ n)))
      (fun t ht => ⟨by linarith [ht.1, hδ_pos n], by linarith [ht.2, hδ_pos n]⟩)
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · exact ht (hη_val_lo n hlt.le)
    · exact ht (hη_val_hi n hgt.le)
  have hη_hc (n : ℕ) : HasCompactSupport (η n) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := T))
      ((subset_tsupport (η n)).trans ((hη_tsupp n).trans Ioo_subset_Icc_self))
  have hη_01 (n : ℕ) (t : ℝ) : 0 ≤ η n t ∧ η n t ≤ 1 := by
    by_cases ht0 : t ≤ 0
    · rw [hη_val_lo n (ht0.trans (hδ_pos n).le)]
      exact ⟨le_rfl, zero_le_one⟩
    · rw [not_le] at ht0
      have hsplit : η n t = (∫ s in (0 : ℝ)..t, ψL n s) - ∫ s in (0 : ℝ)..t, ψR n s :=
        intervalIntegral.integral_sub ((hψL_cd n).continuous.intervalIntegrable _ _)
          ((hψR_cd n).continuous.intervalIntegrable _ _)
      have hL_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ψL n s :=
        intervalIntegral.integral_nonneg ht0.le fun s _ => hψL_nn n s
      have hR_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ψR n s :=
        intervalIntegral.integral_nonneg ht0.le fun s _ => hψR_nn n s
      have hL_le : (∫ s in (0 : ℝ)..t, ψL n s) ≤ 1 := by
        rw [← hψL_mass n, intervalIntegral.integral_of_le ht0.le]
        exact setIntegral_le_integral (hψL_int n) (Eventually.of_forall fun s => hψL_nn n s)
      have hR_le : (∫ s in (0 : ℝ)..t, ψR n s) ≤ 1 := by
        rw [← hψR_mass n, intervalIntegral.integral_of_le ht0.le]
        exact setIntegral_le_integral (hψR_int n) (Eventually.of_forall fun s => hψR_nn n s)
      by_cases ht_mid : t ≤ 2 * δ n
      · have hR_z : (∫ s in (0 : ℝ)..t, ψR n s) = 0 := by
          have hz : ∀ s ∈ uIcc (0 : ℝ) t, ψR n s = 0 := by
            intro s hs
            have hs_le : s ≤ 2 * δ n := (uIcc_of_le ht0.le ▸ hs).2.trans ht_mid
            exact hψR_zero n fun hm => by linarith [hm.1, hδ_4 n, hs_le]
          rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
        rw [hsplit, hR_z, sub_zero]
        exact ⟨hL_nn, hL_le⟩
      · rw [not_le] at ht_mid
        have hL_one : (∫ s in (0 : ℝ)..t, ψL n s) = 1 := by
          rw [← hψL_mass n, intervalIntegral.integral_of_le ht0.le,
            setIntegral_eq_integral_of_forall_compl_eq_zero]
          intro s hs
          exact hψL_zero n fun hm => hs ⟨by linarith [hm.1, hδ_pos n], by linarith [hm.2, ht_mid]⟩
        rw [hsplit, hL_one]
        exact ⟨by linarith, by linarith⟩
  have hineq (n : ℕ) : (∫ t in Ioo 0 T, C t * ψR n t) - (∫ t in Ioo 0 T, C t * ψL n t) ≤
      ∫ t in Ioo 0 T, f t * η n t := by
    have h1 := hdist (η n) (hη_cd2 n) (hη_hc n) (hη_tsupp n) (fun t => (hη_01 n t).1)
    have hCL_int : IntegrableOn (fun t => C t * ψL n t) (Ioo 0 T) volume := by
      refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioo_subset_Icc_self
      exact hC_cont.mul (hψL_cd n).continuous.continuousOn
    have hCR_int : IntegrableOn (fun t => C t * ψR n t) (Ioo 0 T) volume := by
      refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioo_subset_Icc_self
      exact hC_cont.mul (hψR_cd n).continuous.continuousOn
    have heq : -(∫ t in Ioo 0 T, C t * deriv (η n) t) =
        (∫ t in Ioo 0 T, C t * ψR n t) - (∫ t in Ioo 0 T, C t * ψL n t) := by
      have hf_eq : (fun t => C t * deriv (η n) t) = fun t => C t * ψL n t - C t * ψR n t := by
        funext t; rw [hη_deriv_eq n]; ring
      rw [hf_eq, integral_sub hCL_int hCR_int]
      ring
    linarith
  have hRHS_tend : Tendsto (fun n : ℕ => ∫ t in Ioo 0 T, f t * η n t)
      atTop (𝓝 (∫ t in Ioo 0 T, f t)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => ‖f t‖)
      (fun n => hf_int.aestronglyMeasurable.mul
        ((hη_cd2 n).continuous.measurable.aestronglyMeasurable))
      hf_int.norm ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
      rw [norm_mul, Real.norm_of_nonneg (hη_01 n t).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (hη_01 n t).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hev : ∀ᶠ n : ℕ in atTop, η n t = 1 := by
        obtain ⟨N, hN⟩ := exists_nat_gt (T / (2 * min t (T - t)))
        have hmin : 0 < min t (T - t) := lt_min ht.1 (sub_pos.mpr ht.2)
        refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
        have h2δ_lt : 2 * δ n < min t (T - t) := by
          dsimp [δ]
          have hn' : T / (2 * min t (T - t)) < (n : ℝ) + 1 :=
            lt_of_lt_of_le hN (by exact_mod_cast (hn.trans (Nat.le_succ n)))
          rw [div_lt_iff₀ (by positivity)] at hn'
          have h2 : 2 * (T / (4 * ((n : ℝ) + 1))) = T / (2 * ((n : ℝ) + 1)) := by field_simp; ring
          rw [h2, div_lt_iff₀ (by positivity)]
          linarith
        have htL : 2 * δ n < t := h2δ_lt.trans_le (min_le_left _ _)
        have htR : t < T - 2 * δ n := by linarith [h2δ_lt.trans_le (min_le_right t (T - t))]
        have hL_one : (∫ s in (0 : ℝ)..t, ψL n s) = 1 := by
          rw [← hψL_mass n, intervalIntegral.integral_of_le ht.1.le,
            setIntegral_eq_integral_of_forall_compl_eq_zero]
          intro s hs
          exact hψL_zero n fun hm => hs ⟨by linarith [hm.1, hδ_pos n], by linarith [hm.2, htL]⟩
        have hR_zero : (∫ s in (0 : ℝ)..t, ψR n s) = 0 := by
          have hz : ∀ s ∈ uIcc (0 : ℝ) t, ψR n s = 0 := by
            intro s hs
            have hs_le : s ≤ t := (uIcc_of_le ht.1.le ▸ hs).2
            exact hψR_zero n fun hm => by linarith [hm.1, htR, hs_le]
          rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
        dsimp only [η]
        rw [intervalIntegral.integral_sub ((hψL_cd n).continuous.intervalIntegrable _ _)
          ((hψR_cd n).continuous.intervalIntegrable _ _), hL_one, hR_zero, sub_zero]
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => by dsimp only; rw [hn, mul_one])
  have hL_tend : Tendsto (fun n : ℕ => ∫ t in Ioo 0 T, C t * ψL n t) atTop (𝓝 (C 0)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hψL_oo (n : ℕ) : (∫ t in Ioo 0 T, ψL n t) = 1 := by
      rw [← hψL_mass n]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
        hψL_zero n fun hm => ht ⟨by linarith [hm.1, hδ_pos n], by linarith [hm.2, hδ_4 n, hδ_pos n]⟩)
    have hcw := hC_cont 0 ⟨le_rfl, hT.le⟩
    rw [Metric.continuousWithinAt_iff] at hcw
    obtain ⟨ηc, hηc_pos, hηc⟩ := hcw (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (T / (2 * ηc))
    refine ⟨N, fun n hn => ?_⟩
    have h2δ_lt : 2 * δ n < ηc := by
      dsimp [δ]
      have hn' : T / (2 * ηc) < (n : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast (hn.trans (Nat.le_succ n)))
      rw [div_lt_iff₀ (by positivity)] at hn'
      have h2 : 2 * (T / (4 * ((n : ℝ) + 1))) = T / (2 * ((n : ℝ) + 1)) := by field_simp; ring
      rw [h2, div_lt_iff₀ (by positivity)]
      linarith
    have hdiff_eq : (∫ t in Ioo 0 T, C t * ψL n t) - C 0 =
        ∫ t in Ioo 0 T, (C t - C 0) * ψL n t := by
      have h1 : IntegrableOn (fun t => C t * ψL n t) (Ioo 0 T) volume :=
        (hC_cont.mul (hψL_cd n).continuous.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have h2 : IntegrableOn (fun t => C 0 * ψL n t) (Ioo 0 T) volume :=
        (continuousOn_const.mul (hψL_cd n).continuous.continuousOn).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have h3 : (∫ t in Ioo 0 T, C 0 * ψL n t) = C 0 := by
        rw [integral_const_mul, hψL_oo n, mul_one]
      conv_lhs => rw [← h3, ← integral_sub h1 h2]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      ring
    rw [Real.dist_eq, hdiff_eq]
    have hbd : |∫ t in Ioo 0 T, (C t - C 0) * ψL n t| ≤ ∫ t in Ioo 0 T, (ε / 2) * ψL n t := by
      have hi1 : IntegrableOn (fun t => (C t - C 0) * ψL n t) (Ioo 0 T) volume :=
        ((hC_cont.sub continuousOn_const).mul (hψL_cd n).continuous.continuousOn).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hi2 : IntegrableOn (fun t => (ε / 2) * ψL n t) (Ioo 0 T) volume :=
        (continuousOn_const.mul (hψL_cd n).continuous.continuousOn).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hi1.norm hi2 ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψL_nn n t)]
      by_cases hm : t ∈ Ioo (δ n) (2 * δ n)
      · have hdist_t : dist t 0 < ηc := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hm.1, hδ_pos n])]
          exact hm.2.trans h2δ_lt
        have hc := hηc (Ioo_subset_Icc_self ht) hdist_t
        rw [Real.dist_eq] at hc
        exact mul_le_mul_of_nonneg_right hc.le (hψL_nn n t)
      · rw [hψL_zero n hm, mul_zero, mul_zero]
    have heps : (∫ t in Ioo 0 T, (ε / 2) * ψL n t) = ε / 2 := by
      rw [integral_const_mul, hψL_oo n, mul_one]
    linarith [hbd, heps]
  have hR_tend : Tendsto (fun n : ℕ => ∫ t in Ioo 0 T, C t * ψR n t) atTop (𝓝 (C T)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hψR_oo (n : ℕ) : (∫ t in Ioo 0 T, ψR n t) = 1 := by
      rw [← hψR_mass n]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
        hψR_zero n fun hm => ht ⟨by linarith [hm.1, hδ_4 n, hδ_pos n], by linarith [hm.2, hδ_pos n]⟩)
    have hcw := hC_cont T ⟨hT.le, le_rfl⟩
    rw [Metric.continuousWithinAt_iff] at hcw
    obtain ⟨ηc, hηc_pos, hηc⟩ := hcw (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (T / (2 * ηc))
    refine ⟨N, fun n hn => ?_⟩
    have h2δ_lt : 2 * δ n < ηc := by
      dsimp [δ]
      have hn' : T / (2 * ηc) < (n : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast (hn.trans (Nat.le_succ n)))
      rw [div_lt_iff₀ (by positivity)] at hn'
      have h2 : 2 * (T / (4 * ((n : ℝ) + 1))) = T / (2 * ((n : ℝ) + 1)) := by field_simp; ring
      rw [h2, div_lt_iff₀ (by positivity)]
      linarith
    have hdiff_eq : (∫ t in Ioo 0 T, C t * ψR n t) - C T =
        ∫ t in Ioo 0 T, (C t - C T) * ψR n t := by
      have h1 : IntegrableOn (fun t => C t * ψR n t) (Ioo 0 T) volume :=
        (hC_cont.mul (hψR_cd n).continuous.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have h2 : IntegrableOn (fun t => C T * ψR n t) (Ioo 0 T) volume :=
        (continuousOn_const.mul (hψR_cd n).continuous.continuousOn).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have h3 : (∫ t in Ioo 0 T, C T * ψR n t) = C T := by
        rw [integral_const_mul, hψR_oo n, mul_one]
      conv_lhs => rw [← h3, ← integral_sub h1 h2]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      ring
    rw [Real.dist_eq, hdiff_eq]
    have hbd : |∫ t in Ioo 0 T, (C t - C T) * ψR n t| ≤ ∫ t in Ioo 0 T, (ε / 2) * ψR n t := by
      have hi1 : IntegrableOn (fun t => (C t - C T) * ψR n t) (Ioo 0 T) volume :=
        ((hC_cont.sub continuousOn_const).mul (hψR_cd n).continuous.continuousOn).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hi2 : IntegrableOn (fun t => (ε / 2) * ψR n t) (Ioo 0 T) volume :=
        (continuousOn_const.mul (hψR_cd n).continuous.continuousOn).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hi1.norm hi2 ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψR_nn n t)]
      by_cases hm : t ∈ Ioo (T - 2 * δ n) (T - δ n)
      · have hdist_t : dist t T < ηc := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hm.2, hδ_pos n])]
          linarith [hm.1]
        have hc := hηc (Ioo_subset_Icc_self ht) hdist_t
        rw [Real.dist_eq] at hc
        exact mul_le_mul_of_nonneg_right hc.le (hψR_nn n t)
      · rw [hψR_zero n hm, mul_zero, mul_zero]
    have heps : (∫ t in Ioo 0 T, (ε / 2) * ψR n t) = ε / 2 := by
      rw [integral_const_mul, hψR_oo n, mul_one]
    linarith [hbd, heps]
  exact le_of_tendsto_of_tendsto' (hR_tend.sub hL_tend) hRHS_tend hineq

/-- Passing from an upper bound holding for every finite-cost admissible control `w`
to the infimum action `⨅ w (_ : P_adm w), J w`. -/
theorem le_of_forall_admissible_control_le {ι : Sort*} {P_adm : ι → Prop}
    {J : ι → ℝ≥0∞} {F : ℝ → ℝ} {lhs : ℝ}
    (h_ex : ∃ w, P_adm w ∧ J w < ⊤)
    (hF_mono : MonotoneOn F (Ici 0))
    (hF_cont : ContinuousAt F (⨅ (w) (_ : P_adm w), J w).toReal)
    (hle : ∀ w, P_adm w → J w < ⊤ → lhs ≤ F (J w).toReal) :
    (⨅ (w) (_ : P_adm w), J w) < ⊤ ∧
      lhs ≤ F (⨅ (w) (_ : P_adm w), J w).toReal := by
  let A : ℝ≥0∞ := ⨅ (w) (_ : P_adm w), J w
  obtain ⟨w₀, hw₀_adm, hw₀_lt⟩ := h_ex
  have hA_lt : A < ⊤ := (iInf₂_le w₀ hw₀_adm).trans_lt hw₀_lt
  refine ⟨hA_lt, ?_⟩
  have h_eps : ∀ ε : ℝ, 0 < ε → lhs ≤ F (A.toReal + ε) := by
    intro ε hε
    have hlt_enn : A < ENNReal.ofReal (A.toReal + ε) := by
      rw [← ENNReal.ofReal_toReal hA_lt.ne, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      linarith
    rw [show A = ⨅ (w), ⨅ (_ : P_adm w), J w from rfl, iInf_lt_iff] at hlt_enn
    obtain ⟨w, hw⟩ := hlt_enn
    rw [iInf_lt_iff] at hw
    obtain ⟨hw_adm, hw_lt⟩ := hw
    have hw_lt_top : J w < ⊤ := hw_lt.trans ENNReal.ofReal_lt_top
    have hJw_le : (J w).toReal ≤ A.toReal + ε :=
      ENNReal.toReal_le_of_le_ofReal (by linarith [ENNReal.toReal_nonneg (a := A)]) hw_lt.le
    exact (hle w hw_adm hw_lt_top).trans (hF_mono ENNReal.toReal_nonneg
      (add_nonneg ENNReal.toReal_nonneg hε.le) hJw_le)
  have htend : Tendsto (fun ε : ℝ => F (A.toReal + ε)) (𝓝[>] 0) (𝓝 (F A.toReal)) := by
    have hc : ContinuousAt (fun ε : ℝ => A.toReal + ε) 0 := continuousAt_const.add continuousAt_id
    have h1 : Tendsto (fun ε : ℝ => A.toReal + ε) (𝓝[>] 0) (𝓝 A.toReal) := by
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rw [add_zero] at ht
      exact ht
    exact hF_cont.tendsto.comp h1
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε => h_eps ε hε)

end Helpers

section ActionAndVelocityBounds

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P
local notation "Phase" => WithLp 2 (V × V)

/-- Pointwise and time-averaged Cauchy--Schwarz bound on the comparator control term
`|∫ ⟪W_t, x - T_opt(x)⟫ dμ| ≤ W_2(q_t μ_X, σ) √J(g_t, W_t)`. -/
theorem abs_ctrl_le_sqrt_transportCost_mul_action
    (T : ℝ) (hT : 0 < T) (U : V → ℝ) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
    (hg0 : ∀ s, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g s z)
    (hmass : ∀ s, (∫ z, g s z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    (hν : ∀ s, (ν s : Measure P) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
        (fun z => ENNReal.ofReal (g s z)))
    (hmom2 : ∀ s : Icc 0 T, (∫⁻ z : Phase, ‖z‖ₑ ^ (2 : ℝ) ∂((ν s).map (WithLp.toLp 2) : Measure Phase)) < ⊤)
    (W : Z → V) (hW : Measurable W)
    (hcontrol : (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc 0 T hT.le t) z)
      ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)
      ∂volume.restrict (Ioo 0 T)) < ⊤)
    (σ : ProbabilityMeasure V) (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    (T_opt : Icc 0 T → V → V)
    (hT_meas : ∀ s : Icc 0 T, Measurable (T_opt s))
    (hT_push : ∀ s : Icc 0 T, ((ν s).map Prod.fst : Measure V).map (T_opt s) = (σ : Measure V))
    (hT_opt : ∀ s : Icc 0 T,
      (∫⁻ x : V, edist x (T_opt s x) ^ (2 : ℝ) ∂((ν s).map Prod.fst : Measure V)) =
        transportCost 2 ((ν s).map Prod.fst) σ)
    (hD_cont : Continuous (fun s : Icc 0 T =>
      (1 / 2 : ℝ) * (transportCost 2 ((ν s).map Prod.fst) σ).toReal))
    (hCtrl_int : IntegrableOn (fun t : ℝ =>
      ∫ z : P, ⟪W (t, z), z.1 - T_opt (projIcc 0 T hT.le t) z.1⟫
        ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) (Ioo 0 T) volume) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let J_at : ℝ → ℝ := fun t =>
      (∫⁻ z : P, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ).toReal
    let Ctrl_ext : ℝ → ℝ := fun t =>
      ∫ z : P, ⟪W (t, z), z.1 - T_opt (projIcc 0 T hT.le t) z.1⟫ ∂μ
    let Wx_sq_at : ℝ → ℝ := fun t =>
      (transportCost 2 ((ν (projIcc 0 T hT.le t)).map Prod.fst) σ).toReal
    AEMeasurable (fun t => ∫⁻ z : P, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ) (volume.restrict (Ioo 0 T)) ∧
      IntegrableOn Wx_sq_at (Ioo 0 T) volume ∧
      IntegrableOn J_at (Ioo 0 T) volume ∧
      (∫ t in Ioo 0 T, J_at t) =
        (∫⁻ t, ∫⁻ z : P, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
          ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ ∂volume.restrict (Ioo 0 T)).toReal ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        |Ctrl_ext t| ≤ Real.sqrt (Wx_sq_at t) * Real.sqrt (J_at t)) ∧
      (∫ t in Ioo 0 T, Ctrl_ext t) / T ≤
        Real.sqrt ((∫ t in Ioo 0 T, Wx_sq_at t) / T) *
          Real.sqrt ((∫ t in Ioo 0 T, J_at t) / T) := by
  intro μ J_at Ctrl_ext Wx_sq_at
  let κ := probabilityCurveKernel hT.le ν
  let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
  have hd := narrow_curve_joint_density hT.le ν μ g hg0 hmass hν
  have hf_m : Measurable f := hd.1
  have hf0 : ∀ p, 0 ≤ f p := hd.2.1
  have hagree (t : ℝ) : (fun z => f (t, z)) =ᵐ[μ] g (projIcc 0 T hT.le t) := by
    apply Probability.kernel_density_ae_eq_of_withDensity κ μ t
      (integrable_of_integral_eq_one (hmass (projIcc 0 T hT.le t))).aemeasurable
      (hg0 (projIcc 0 T hT.le t))
    exact hν (projIcc 0 T hT.le t)
  have hJ_enn_eq (t : ℝ) :
      (∫⁻ z : P, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ) =
        ∫⁻ z : P, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f (t, z)) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hagree t] with z hz
    rw [hz]
  have hJ_enn_meas : Measurable (fun t : ℝ =>
      ∫⁻ z : P, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f (t, z)) ∂μ) :=
    ((hW.eNorm.pow_const 2).div hf_m.ennreal_ofReal).lintegral_prod_right'
  have hJ_enn_aem : AEMeasurable (fun t => ∫⁻ z : P, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ) (volume.restrict (Ioo 0 T)) := by
    simpa only [← hJ_enn_eq] using hJ_enn_meas.aemeasurable
  have hJ_lt_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫⁻ z : P, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ) < ⊤ :=
    ae_lt_top' hJ_enn_aem hcontrol.ne
  have hJ_int : IntegrableOn J_at (Ioo 0 T) volume :=
    integrable_toReal_of_lintegral_ne_top hJ_enn_aem hcontrol.ne
  have hJ_eq_tot : (∫ t in Ioo 0 T, J_at t) =
      (∫⁻ t, ∫⁻ z : P, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ ∂volume.restrict (Ioo 0 T)).toReal := by
    have heq1 : (∫⁻ t, ENNReal.ofReal (J_at t) ∂volume.restrict (Ioo 0 T)) =
        ∫⁻ t, ∫⁻ z : P, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
          ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ ∂volume.restrict (Ioo 0 T) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hJ_lt_ae] with t ht
      exact ENNReal.ofReal_toReal ht.ne
    have h2 : ENNReal.ofReal (∫ t in Ioo 0 T, J_at t) =
        ∫⁻ t, ENNReal.ofReal (J_at t) ∂volume.restrict (Ioo 0 T) :=
      ofReal_integral_eq_lintegral_ofReal hJ_int (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    rw [← h2] at heq1
    rw [← heq1, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  have hsp_mom2 (s : Icc 0 T) :
      (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂((ν s).map Prod.fst : Measure V)) < ⊤ := by
    have hm_toLp : Continuous (WithLp.toLp 2 : P → Phase) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous
    have hrew : (((ν s).map (WithLp.toLp 2)).map (fun z : Phase => z.fst) : Measure V) =
        ((ν s).map Prod.fst : Measure V) := by
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map,
        Measure.map_map (WithLp.continuous_fst 2 V V).measurable hm_toLp.measurable]
      rfl
    rw [← hrew, ProbabilityMeasure.toMeasure_map,
      lintegral_map (by fun_prop) (WithLp.continuous_fst 2 V V).measurable]
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) (hmom2 s)
    rw [eNorm_two_withLp_prod z]
    exact le_self_add
  have hdisp_cost (s : Icc 0 T) :
      transportCost 2 ((ν s).map Prod.fst) σ < ⊤ ∧
      (∫ x : V, ‖x - T_opt s x‖ ^ 2 ∂((ν s).map Prod.fst : Measure V)) =
        (transportCost 2 ((ν s).map Prod.fst) σ).toReal := by
    let μ_s : Measure V := ((ν s).map Prod.fst : Measure V)
    have hμs_sq : Integrable (fun x : V => ‖x‖ ^ 2) μ_s := by
      refine ⟨(continuous_norm.pow 2).measurable.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
      have heq : (fun x : V => ENNReal.ofReal (‖x‖ ^ 2)) = fun x : V => ‖x‖ₑ ^ (2 : ℝ) := by
        funext x; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
      rw [heq]; exact hsp_mom2 s
    have hσ_sq : Integrable (fun y : V => ‖y‖ ^ 2) (σ : Measure V) := by
      refine ⟨(continuous_norm.pow 2).measurable.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
      have heq : (fun y : V => ENNReal.ofReal (‖y‖ ^ 2)) = fun y : V => ‖y‖ₑ ^ (2 : ℝ) := by
        funext y; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
      rw [heq]; exact hσ2
    have hT_sq : Integrable (fun x : V => ‖T_opt s x‖ ^ 2) μ_s := by
      have h1 : Integrable (fun x : V => ‖T_opt s x‖ ^ 2) μ_s ↔
          Integrable (fun y : V => ‖y‖ ^ 2) (μ_s.map (T_opt s)) :=
        (integrable_map_measure ((continuous_norm.pow 2).measurable.aestronglyMeasurable)
          (hT_meas s).aemeasurable).symm
      rw [h1, show μ_s.map (T_opt s) = (σ : Measure V) from hT_push s]
      exact hσ_sq
    have hdisp_int : Integrable (fun x : V => ‖x - T_opt s x‖ ^ 2) μ_s := by
      have hm : AEStronglyMeasurable (fun x : V => ‖x - T_opt s x‖ ^ 2) μ_s :=
        ((measurable_id.sub (hT_meas s)).norm.pow_const 2).aestronglyMeasurable
      refine ((hμs_sq.const_mul 2).add (hT_sq.const_mul 2)).mono' hm (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
      have htri : ‖x - T_opt s x‖ ≤ ‖x‖ + ‖T_opt s x‖ := norm_sub_le _ _
      nlinarith [norm_nonneg (x - T_opt s x), norm_nonneg x, norm_nonneg (T_opt s x),
        htri, sq_nonneg (‖x‖ - ‖T_opt s x‖)]
    have heq_cost : ENNReal.ofReal (∫ x : V, ‖x - T_opt s x‖ ^ 2 ∂μ_s) =
        transportCost 2 ((ν s).map Prod.fst) σ := by
      rw [ofReal_integral_eq_lintegral_ofReal hdisp_int (Eventually.of_forall fun _ => sq_nonneg _),
        ← hT_opt s]
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two, eDist_eq_eNorm_sub]
    refine ⟨?_, ?_⟩
    · rw [← heq_cost]; exact ENNReal.ofReal_lt_top
    · rw [← heq_cost, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hCtrl_pt : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      |Ctrl_ext t| ≤ Real.sqrt (Wx_sq_at t) * Real.sqrt (J_at t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hJ_lt_ae] with t _ht hJt
    let ts := projIcc 0 T hT.le t
    have hW0_ae : ∀ᵐ z : P ∂μ, f (t, z) = 0 → W (t, z) = 0 := by
      have hJt_f : (∫⁻ z : P, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f (t, z)) ∂μ) < ⊤ := by
        simpa only [← hJ_enn_eq t] using hJt
      have hm_div : Measurable (fun z : P => (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f (t, z))) :=
        (((hW.comp (measurable_const.prodMk measurable_id)).eNorm.pow_const 2).div
          ((hf_m.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal))
      filter_upwards [ae_lt_top hm_div hJt_f.ne] with z hz hfz
      by_contra hW0
      have hpos : (0 : ℝ≥0∞) < (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 := by
        rw [pos_iff_ne_zero]; simp [hW0]
      rw [hfz, ENNReal.ofReal_zero, ENNReal.div_zero hpos.ne'] at hz
      exact lt_irrefl ⊤ hz
    let a : P → ℝ := fun z => if f (t, z) = 0 then 0 else ‖W (t, z)‖ / Real.sqrt (f (t, z))
    let b : P → ℝ := fun z => Real.sqrt (f (t, z)) * ‖z.1 - T_opt ts z.1‖
    have ha0 (z : P) : 0 ≤ a z := by
      dsimp only [a]; split_ifs <;> positivity
    have hb0 (z : P) : 0 ≤ b z := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have ham : Measurable a :=
      Measurable.ite (measurableSet_eq_fun (hf_m.comp (measurable_const.prodMk measurable_id))
        measurable_const) measurable_const
        ((hW.comp (measurable_const.prodMk measurable_id)).norm.div
          (hf_m.comp (measurable_const.prodMk measurable_id)).sqrt)
    have hbm : Measurable b :=
      (hf_m.comp (measurable_const.prodMk measurable_id)).sqrt.mul
        ((measurable_fst.sub ((hT_meas ts).comp measurable_fst)).norm)
    have ha2_eq (z : P) : ENNReal.ofReal (a z ^ 2) =
        if f (t, z) = 0 then 0 else (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f (t, z)) := by
      dsimp only [a]
      split_ifs with hfz
      · simp
      · have hfp : 0 < f (t, z) := lt_of_le_of_ne (hf0 (t, z)) (Ne.symm hfz)
        rw [div_pow, Real.sq_sqrt hfp.le, ENNReal.ofReal_div_of_pos hfp, ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm]
        rfl
    have ha2_le (z : P) : ENNReal.ofReal (a z ^ 2) ≤
        (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f (t, z)) := by
      rw [ha2_eq z]; split_ifs <;> simp
    have ha2_lint_eq : (∫⁻ z : P, ENNReal.ofReal (a z ^ 2) ∂μ) =
        ∫⁻ z : P, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f (t, z)) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hW0_ae] with z hzW
      rw [ha2_eq z]
      split_ifs with hfz
      · rw [hzW hfz, nnNorm_zero, ENNReal.coe_zero, zero_pow (by norm_num), ENNReal.zero_div]
      · rfl
    have ha2_int : Integrable (fun z : P => a z ^ 2) μ := by
      refine ⟨(ham.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _), ha2_lint_eq,
        ← hJ_enn_eq t]
      exact hJt
    have ha2_val : (∫ z : P, a z ^ 2 ∂μ) = J_at t := by
      have h1 : ENNReal.ofReal (∫ z : P, a z ^ 2 ∂μ) = ENNReal.ofReal (J_at t) := by
        rw [ofReal_integral_eq_lintegral_ofReal ha2_int (Eventually.of_forall fun _ => sq_nonneg _),
          ha2_lint_eq, ← hJ_enn_eq t, ENNReal.ofReal_toReal hJt.ne]
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) ENNReal.toReal_nonneg).mp h1
    have hν_eq_f : (ν ts : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (f (t, z))) :=
      ((hd.2.2.1 t).2.2).symm
    have hdisp_P : Integrable (fun z : P => ‖z.1 - T_opt ts z.1‖ ^ 2) (ν ts : Measure P) ∧
        (∫ z : P, ‖z.1 - T_opt ts z.1‖ ^ 2 ∂(ν ts : Measure P)) = Wx_sq_at t := by
      have h1 : Integrable (fun x : V => ‖x - T_opt ts x‖ ^ 2) ((ν ts).map Prod.fst : Measure V) := by
        have hm : AEStronglyMeasurable (fun x : V => ‖x - T_opt ts x‖ ^ 2)
            ((ν ts).map Prod.fst : Measure V) :=
          ((measurable_id.sub (hT_meas ts)).norm.pow_const 2).aestronglyMeasurable
        -- Use `heq_cost` from `hdisp_cost ts` directly via `hasFiniteIntegral_iff_ofReal`
        refine ⟨hm, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
        have hcost := (hdisp_cost ts).1
        rw [← hT_opt ts] at hcost
        convert hcost using 1
        refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two, eDist_eq_eNorm_sub]
      have hmap_int : Integrable (fun z : P => ‖z.1 - T_opt ts z.1‖ ^ 2) (ν ts : Measure P) := by
        rw [ProbabilityMeasure.toMeasure_map] at h1
        exact (integrable_map_measure
          (((measurable_id.sub (hT_meas ts)).norm.pow_const 2).aestronglyMeasurable)
          measurable_fst.aemeasurable).mp h1
      have hmap_eq : (∫ z : P, ‖z.1 - T_opt ts z.1‖ ^ 2 ∂(ν ts : Measure P)) =
          ∫ x : V, ‖x - T_opt ts x‖ ^ 2 ∂((ν ts).map Prod.fst : Measure V) := by
        rw [ProbabilityMeasure.toMeasure_map]
        exact (integral_map measurable_fst.aemeasurable
          (((measurable_id.sub (hT_meas ts)).norm.pow_const 2).aestronglyMeasurable)).symm
      exact ⟨hmap_int, hmap_eq.trans (hdisp_cost ts).2⟩
    have hfm_t : Measurable (fun z : P => f (t, z)) :=
      hf_m.comp (measurable_const.prodMk measurable_id)
    have hb2_int : Integrable (fun z : P => b z ^ 2) μ := by
      have h_wd := hdisp_P.1
      rw [hν_eq_f, integrable_withDensity_iff_integrable_smul₀'
        hfm_t.ennreal_ofReal.aemeasurable
        (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)] at h_wd
      refine h_wd.congr (Eventually.of_forall fun z => ?_)
      dsimp only [b]
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hf0 (t, z)), mul_pow, Real.sq_sqrt (hf0 (t, z))]
    have hb2_val : (∫ z : P, b z ^ 2 ∂μ) = Wx_sq_at t := by
      have h1 := hdisp_P.2
      rw [hν_eq_f, integral_withDensity_eq_integral_toReal_smul₀
        hfm_t.ennreal_ofReal.aemeasurable
        (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)] at h1
      rw [← h1]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only [b]
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hf0 (t, z)), mul_pow, Real.sq_sqrt (hf0 (t, z))]
    obtain ⟨hab_int, hab_cs⟩ := integral_mul_le_sqrt_mul_sqrt_gen ha0 hb0
      ham.aestronglyMeasurable hbm.aestronglyMeasurable ha2_int hb2_int
    rw [ha2_val, hb2_val] at hab_cs
    have hinner_bd : ∀ᵐ z : P ∂μ, ‖⟪W (t, z), z.1 - T_opt ts z.1⟫‖ ≤ a z * b z := by
      filter_upwards [hW0_ae] with z hzW
      rw [Real.norm_eq_abs]
      by_cases hfz : f (t, z) = 0
      · rw [hzW hfz, inner_zero_left, abs_zero]
        exact mul_nonneg (ha0 z) (hb0 z)
      · have hfp : 0 < f (t, z) := lt_of_le_of_ne (hf0 (t, z)) (Ne.symm hfz)
        have hsq : Real.sqrt (f (t, z)) ≠ 0 := (Real.sqrt_pos.mpr hfp).ne'
        calc
          |⟪W (t, z), z.1 - T_opt ts z.1⟫| ≤ ‖W (t, z)‖ * ‖z.1 - T_opt ts z.1‖ :=
            abs_real_inner_le_norm (W (t, z)) (z.1 - T_opt ts z.1)
          _ = (‖W (t, z)‖ / Real.sqrt (f (t, z))) * (Real.sqrt (f (t, z)) * ‖z.1 - T_opt ts z.1‖) := by
            field_simp [hsq]
          _ = a z * b z := by
            dsimp only [a, b]
            rw [ite_eq_right_iff.mpr (fun heq => absurd heq hfz)]
    calc
      |Ctrl_ext t| ≤ ∫ z : P, |⟪W (t, z), z.1 - T_opt ts z.1⟫| ∂μ := by
        dsimp only [Ctrl_ext]
        change |∫ z : P, ⟪W (t, z), z.1 - T_opt ts z.1⟫ ∂μ| ≤
          ∫ z : P, |⟪W (t, z), z.1 - T_opt ts z.1⟫| ∂μ
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := μ) fun z : P => ⟪W (t, z), z.1 - T_opt ts z.1⟫
      _ ≤ ∫ z : P, a z * b z ∂μ := by
        have h1 : Integrable (fun z : P => |⟪W (t, z), z.1 - T_opt ts z.1⟫|) μ := by
          refine hab_int.mono' ?_ (hinner_bd.mono fun z hz => by
            simpa only [abs_abs, Real.norm_eq_abs] using hz)
          exact (continuous_abs.measurable.comp
            ((continuous_inner (𝕜 := ℝ) (E := V)).measurable.comp
              ((hW.comp (measurable_const.prodMk measurable_id)).prodMk
                (measurable_fst.sub ((hT_meas ts).comp measurable_fst))))).aestronglyMeasurable
        exact integral_mono_ae h1 hab_int (hinner_bd.mono fun z hz => by
          simpa only [Real.norm_eq_abs] using hz)
      _ ≤ Real.sqrt (Wx_sq_at t) * Real.sqrt (J_at t) := by linarith
  have hWx_cont : ContinuousOn Wx_sq_at (Icc 0 T) := by
    have hD2 : Continuous (fun s : Icc 0 T => (transportCost 2 ((ν s).map Prod.fst) σ).toReal) := by
      have heq : (fun s : Icc 0 T => (transportCost 2 ((ν s).map Prod.fst) σ).toReal) =
          fun s : Icc 0 T => 2 * ((1 / 2 : ℝ) * (transportCost 2 ((ν s).map Prod.fst) σ).toReal) := by
        funext s; ring
      rw [heq]
      exact continuous_const.mul hD_cont
    exact (hD2.comp continuous_projIcc).continuousOn
  have hWx_int : IntegrableOn Wx_sq_at (Ioo 0 T) volume :=
    hWx_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have _ : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  obtain ⟨hcross_int, hcs⟩ := integral_mul_le_sqrt_mul_sqrt_gen
    (μ := volume.restrict (Ioo 0 T))
    (fun t => Real.sqrt_nonneg (Wx_sq_at t))
    (fun t => Real.sqrt_nonneg (J_at t))
    (Real.continuous_sqrt.comp_aestronglyMeasurable hWx_int.aestronglyMeasurable)
    (Real.continuous_sqrt.comp_aestronglyMeasurable hJ_int.aestronglyMeasurable)
    (hWx_int.congr_fun (fun t _ => (Real.sq_sqrt ENNReal.toReal_nonneg).symm) measurableSet_Ioo |>.symm |> fun h =>
      hWx_int.congr (Eventually.of_forall fun t => (Real.sq_sqrt ENNReal.toReal_nonneg).symm))
    (hJ_int.congr (Eventually.of_forall fun t => (Real.sq_sqrt ENNReal.toReal_nonneg).symm))
  have hcs_div : (∫ t in Ioo 0 T, Ctrl_ext t) / T ≤
      Real.sqrt ((∫ t in Ioo 0 T, Wx_sq_at t) / T) *
        Real.sqrt ((∫ t in Ioo 0 T, J_at t) / T) := by
    have hle1 : (∫ t in Ioo 0 T, Ctrl_ext t) ≤
        ∫ t in Ioo 0 T, Real.sqrt (Wx_sq_at t) * Real.sqrt (J_at t) :=
      integral_mono_ae hCtrl_int hcross_int
        (hCtrl_pt.mono fun t ht => (le_abs_self _).trans ht)
    have hA_sq : (∫ t in Ioo 0 T, Real.sqrt (Wx_sq_at t) ^ 2) = ∫ t in Ioo 0 T, Wx_sq_at t :=
      integral_congr_ae (Eventually.of_forall fun t => Real.sq_sqrt ENNReal.toReal_nonneg)
    have hB_sq : (∫ t in Ioo 0 T, Real.sqrt (J_at t) ^ 2) = ∫ t in Ioo 0 T, J_at t :=
      integral_congr_ae (Eventually.of_forall fun t => Real.sq_sqrt ENNReal.toReal_nonneg)
    rw [hA_sq, hB_sq] at hcs
    have hdiv := div_le_div_of_nonneg_right (hle1.trans hcs) hT.le
    have hWx_nn : 0 ≤ ∫ t in Ioo 0 T, Wx_sq_at t := integral_nonneg fun _ => ENNReal.toReal_nonneg
    have hJ_nn : 0 ≤ ∫ t in Ioo 0 T, J_at t := integral_nonneg fun _ => ENNReal.toReal_nonneg
    have hrw : Real.sqrt (∫ t in Ioo 0 T, Wx_sq_at t) * Real.sqrt (∫ t in Ioo 0 T, J_at t) / T =
        Real.sqrt ((∫ t in Ioo 0 T, Wx_sq_at t) / T) *
          Real.sqrt ((∫ t in Ioo 0 T, J_at t) / T) := by
      rw [Real.sqrt_div hWx_nn, Real.sqrt_div hJ_nn]
      have hsqT : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT.le
      have hT_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
      field_simp [hT_ne]
      rw [Real.sq_sqrt hT.le]
    exact hdiv.trans_eq hrw
  exact ⟨hJ_enn_aem, hWx_int, hJ_int, hJ_eq_tot, hCtrl_pt, hcs_div⟩

/-- Disintegrated fiberwise conditional Gaussian HWI and LSI averaged over `(0, T)`. -/
theorem avg_velocity_entropy_hwi_and_lsi
    (T : ℝ) (hT : 0 < T) (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
    (hg0 : ∀ s, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g s z)
    (hmass : ∀ s, (∫ z, g s z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    (hν : ∀ s, (ν s : Measure P) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
        (fun z => ENNReal.ofReal (g s z)))
    (hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
      (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))
      ∂volume.restrict (Ioo 0 T)) < ⊤)
    (hkl_finite : ∀ s : Icc 0 T,
      klDiv (ν s : Measure P) ((gibbsMeasure volume U hZ).prod (stdGaussian V)) ≠ ⊤ ∧
      klDiv ((ν s).map Prod.fst : Measure V) (gibbsMeasure volume U hZ) ≠ ⊤) :
    let μ_X := gibbsMeasure volume U hZ
    let κ_v := stdGaussian V
    let μ := μ_X.prod κ_v
    let κ_curv := probabilityCurveKernel hT.le ν
    let f : Z → ℝ := fun p => (κ_curv.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let q_f : ℝ → V → ℝ := fun t x => ∫ v, f (t, (x, v)) ∂κ_v
    let h_f : ℝ → P → ℝ := fun t p => if q_f t p.1 = 0 then 1 else f (t, p) / q_f t p.1
    let η_tx : ℝ → V → ProbabilityMeasure V := fun t x =>
      ⟨κ_v.withDensity (fun v => ENNReal.ofReal (h_f t (x, v))),
        isProbabilityMeasure_withDensity_ofReal
          (Eventually.of_forall fun v =>
            conditional_density_nonneg (g := fun q : V × V => f (t, q))
              (fun _ => ENNReal.toReal_nonneg) (x, v))
          (integral_conditional_density (g := fun q : V × V => f (t, q)) x)⟩
    let Wv_sq_at : ℝ → ℝ := fun t =>
      ∫ x : V, q_f t x * (wasserstein 2 (η_tx t x) ⟨κ_v, inferInstance⟩).toReal ^ 2 ∂μ_X
    let I_at : ℝ → ℝ := fun t =>
      (velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
        (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))).toReal
    let H_v_ext : ℝ → ℝ := fun t =>
      (klDiv (ν (projIcc 0 T hT.le t) : Measure P) μ).toReal -
        (klDiv ((ν (projIcc 0 T hT.le t)).map Prod.fst : Measure V) μ_X).toReal
    Measurable Wv_sq_at ∧
      IntegrableOn Wv_sq_at (Ioo 0 T) volume ∧
      IntegrableOn I_at (Ioo 0 T) volume ∧
      IntegrableOn H_v_ext (Ioo 0 T) volume ∧
      (∫ t in Ioo 0 T, I_at t) =
        (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
          (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))
          ∂volume.restrict (Ioo 0 T)).toReal ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        0 ≤ H_v_ext t ∧
        H_v_ext t ≤ (1 / 2 : ℝ) * I_at t ∧
        0 ≤ Wv_sq_at t ∧
        Wv_sq_at t ≤ 4 * I_at t ∧
        H_v_ext t ≤ Real.sqrt (Wv_sq_at t) * Real.sqrt (I_at t) - (1 / 2 : ℝ) * Wv_sq_at t) ∧
      (∫ t in Ioo 0 T, H_v_ext t) / T ≤ (1 / 2 : ℝ) * ((∫ t in Ioo 0 T, I_at t) / T) ∧
      (∫ t in Ioo 0 T, H_v_ext t) / T ≤
        Real.sqrt ((∫ t in Ioo 0 T, Wv_sq_at t) / T) *
          Real.sqrt ((∫ t in Ioo 0 T, I_at t) / T) -
        (1 / 2 : ℝ) * ((∫ t in Ioo 0 T, Wv_sq_at t) / T) := by
  intro μ_X κ_v μ κ_curv f q_f h_f η_tx Wv_sq_at I_at H_v_ext
  let τ := (volume : Measure ℝ).restrict (Ioo 0 T)
  have _ : IsFiniteMeasure τ := ⟨by simp⟩
  have hd := narrow_curve_joint_density hT.le ν μ g hg0 hmass hν
  have hf_m : Measurable f := hd.1
  have hf0 : ∀ p, 0 ≤ f p := hd.2.1
  have hagree (t : ℝ) : (fun z => f (t, z)) =ᵐ[μ] g (projIcc 0 T hT.le t) := by
    apply Probability.kernel_density_ae_eq_of_withDensity κ_curv μ t
      (integrable_of_integral_eq_one (hmass (projIcc 0 T hT.le t))).aemeasurable
      (hg0 (projIcc 0 T hT.le t))
    exact hν (projIcc 0 T hT.le t)
  have hF_aem : AEMeasurable (fun t => velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
      (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))) τ :=
    narrow_curve_fisher_aemeasurable hT.le τ U hU hZ ν g hg0 hmass hν
  have hF_lt_ae : ∀ᵐ t ∂τ, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
      (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t)) < ⊤ :=
    ae_lt_top' hF_aem hFisher.ne
  have hI_int : IntegrableOn I_at (Ioo 0 T) volume :=
    integrable_toReal_of_lintegral_ne_top hF_aem hFisher.ne
  have hI_eq_tot : (∫ t in Ioo 0 T, I_at t) =
      (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
        (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t)) ∂τ).toReal := by
    have h1 : (∫⁻ t, ENNReal.ofReal (I_at t) ∂τ) =
        ∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
          (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t)) ∂τ :=
      lintegral_congr_ae (hF_lt_ae.mono fun t ht => ENNReal.ofReal_toReal ht.ne)
    have h2 : ENNReal.ofReal (∫ t in Ioo 0 T, I_at t) = ∫⁻ t, ENNReal.ofReal (I_at t) ∂τ :=
      ofReal_integral_eq_lintegral_ofReal hI_int (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    rw [← h2] at h1
    rw [← h1, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  let f_pair : (ℝ × V) × V → ℝ := fun q => f (q.1.1, (q.1.2, q.2))
  have hf_pair_m : Measurable f_pair :=
    hf_m.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hq_pair_m : Measurable (fun tx : ℝ × V => ∫ v, f_pair (tx, v) ∂κ_v) :=
    hf_pair_m.stronglyMeasurable.integral_prod_right'.measurable
  have hh_pair_m : Measurable (fun q : (ℝ × V) × V =>
      if (∫ v, f_pair (q.1, v) ∂κ_v) = 0 then 1 else f_pair q / ∫ v, f_pair (q.1, v) ∂κ_v) :=
    conditional_density_measurable hf_pair_m
  have hη_pair_m : Measurable (fun tx : ℝ × V => η_tx tx.1 tx.2) := by
    change Measurable (fun tx : ℝ × V =>
      (⟨κ_v.withDensity (fun v => ENNReal.ofReal
        (if (∫ w, f_pair (tx, w) ∂κ_v) = 0 then 1 else f_pair (tx, v) / ∫ w, f_pair (tx, w) ∂κ_v)),
        _⟩ : ProbabilityMeasure V))
    exact measurable_probabilityMeasure_withDensity hh_pair_m _
  let κ_pm : ProbabilityMeasure V := ⟨κ_v, inferInstance⟩
  have hW_pair_m : Measurable (fun tx : ℝ × V =>
      (∫ v, f_pair (tx, v) ∂κ_v) * (wasserstein 2 (η_tx tx.1 tx.2) κ_pm).toReal ^ 2) :=
    hq_pair_m.mul ((ENNReal.measurable_toReal.comp ((measurable_wasserstein_two_left κ_pm).comp hη_pair_m)).pow_const 2)
  have hWv_meas : Measurable Wv_sq_at :=
    hW_pair_m.stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨H_grad, _hH_sm, hH_mem, hweak_G, _hG_act⟩ :=
    narrow_curve_fisher_joint_gradient hT.le τ U hU hZ ν g hg0 hmass hν hFisher
  have hback : (volume : Measure P) ≪ μ := by
    dsimp only [μ]
    rw [gibbs_prod_stdGaussian_eq_withDensity U hZ]
    exact withDensity_absolutelyContinuous'
      (contDiff_gibbs_phase_density U hU).continuous.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (gibbs_phase_density_pos U hZ z)).ne')
  have hμ_ac_vol : μ ≪ volume := by
    dsimp only [μ]
    rw [gibbs_prod_stdGaussian_eq_withDensity U hZ]
    exact withDensity_absolutelyContinuous _ _
  have hG_sq_int : Integrable (fun p : Z => ‖H_grad p‖ ^ 2) (τ.prod μ) :=
    (memLp_two_iff_integrable_sq hH_mem.norm.aestronglyMeasurable).mp hH_mem.norm
  have hG_slice_mem : ∀ᵐ t ∂τ, MemLp (fun z : P => H_grad (t, z)) 2 μ := by
    let H₀ := hH_mem.aestronglyMeasurable.mk H_grad
    have hH₀_sm : StronglyMeasurable H₀ := hH_mem.aestronglyMeasurable.stronglyMeasurable_mk
    have hH_ae : H_grad =ᵐ[τ.prod μ] H₀ := hH_mem.aestronglyMeasurable.ae_eq_mk
    filter_upwards [hG_sq_int.prod_right_ae, Measure.ae_ae_of_ae_prod hH_ae] with t hsq ht_eq
    have hsm : AEStronglyMeasurable (fun z : P => H_grad (t, z)) μ :=
      (hH₀_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
        (Filter.Eventually.mono ht_eq fun _ h => h.symm)
    have hnorm : MemLp (fun z : P => ‖H_grad (t, z)‖) 2 μ :=
      (memLp_two_iff_integrable_sq hsm.norm).mpr hsq
    exact hnorm.mono' hsm (Eventually.of_forall fun _ => le_rfl)
  let μ_sp : C(Icc 0 T, ProbabilityMeasure V) :=
    ⟨fun s => (ν s).map Prod.fst, (ProbabilityMeasure.continuous_map continuous_fst).comp ν.continuous⟩
  have hκ_dom : ∀ t : ℝ, κ_curv t ≪ μ := fun t => by
    change (ν (projIcc 0 T hT.le t) : Measure P) ≪ μ
    rw [hν]; exact withDensity_absolutelyContinuous _ _
  have hκ_sp_dom : ∀ t : ℝ, probabilityCurveKernel hT.le μ_sp t ≪ μ_X := fun t => by
    change ((ν (projIcc 0 T hT.le t)).map Prod.fst : Measure V) ≪ μ_X
    rw [ProbabilityMeasure.toMeasure_map, ← Measure.fst_prod (μ := μ_X) (ν := κ_v)]
    exact (hκ_dom t).map measurable_fst
  let τ₀ : Measure ℝ := (ENNReal.ofReal T)⁻¹ • volume.restrict (Ioo 0 T)
  have : IsProbabilityMeasure τ₀ := normalized_open_time_isProbabilityMeasure hT
  have htot_meas : Measurable (fun t : ℝ => klDiv (ν (projIcc 0 T hT.le t) : Measure P) μ) :=
    (Probability.kernel_klDiv_measurable_and_compProd_eq_lintegral τ₀ μ κ_curv hκ_dom).1
  have hsp_meas : Measurable (fun t : ℝ => klDiv ((ν (projIcc 0 T hT.le t)).map Prod.fst : Measure V) μ_X) :=
    (Probability.kernel_klDiv_measurable_and_compProd_eq_lintegral τ₀ μ_X
      (probabilityCurveKernel hT.le μ_sp) hκ_sp_dom).1
  have hHv_meas : Measurable H_v_ext :=
    (ENNReal.measurable_toReal.comp htot_meas).sub (ENNReal.measurable_toReal.comp hsp_meas)
  have hpt_all : ∀ᵐ t ∂τ,
      0 ≤ H_v_ext t ∧
      H_v_ext t ≤ (1 / 2 : ℝ) * I_at t ∧
      0 ≤ Wv_sq_at t ∧
      Wv_sq_at t ≤ 4 * I_at t ∧
      H_v_ext t ≤ Real.sqrt (Wv_sq_at t) * Real.sqrt (I_at t) - (1 / 2 : ℝ) * Wv_sq_at t := by
    filter_upwards [hF_lt_ae, hweak_G, hG_slice_mem, hG_sq_int.prod_right_ae] with
      t hFt hwg_t hH_mem_t hH_sq_t
    let ts := projIcc 0 T hT.le t
    have hf_mt : Measurable (fun z : P => f (t, z)) :=
      hf_m.comp (measurable_const.prodMk measurable_id)
    have hf0_t : ∀ z : P, 0 ≤ f (t, z) := fun z => hf0 (t, z)
    have hf_mass_t : (∫ z : P, f (t, z) ∂μ) = 1 := (hd.2.2.1 t).2.1
    have hroot_eq : (fun z : P => Real.sqrt (g ts z)) =ᵐ[volume]
        fun z : P => Real.sqrt (f (t, z)) :=
      Filter.Eventually.mono (hback.ae_le (hagree t)) fun z hz => congrArg Real.sqrt hz.symm
    have hwg_f : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
        (fun z : P => Real.sqrt (f (t, z))) (fun z : P => H_grad (t, z)) :=
      hwg_t.congr_ae (by simpa only [Opens.coe_top, Measure.restrict_univ] using hroot_eq)
        EventuallyEq.rfl
    have hI_eq_t : I_at t = 4 * ∫ z : P, ‖H_grad (t, z)‖ ^ 2 ∂μ := by
      have hf_eq : velocityFisherInformation U hZ (g ts) (hg0 ts) (hmass ts) =
          velocityFisherInformation U hZ (fun z => f (t, z)) (Eventually.of_forall hf0_t) hf_mass_t :=
        velocityFisherInformation_congr_ae U hZ (g ts) (hg0 ts) (hmass ts) hU
          (Eventually.of_forall hf0_t) hf_mass_t (hagree t).symm
      rw [velocityFisherInformation_eq_lintegral U hZ _ _ _ hwg_f] at hf_eq
      have hlint_eq : (∫⁻ z : P, ENNReal.ofReal (‖H_grad (t, z)‖ ^ 2) ∂μ) =
          ENNReal.ofReal (∫ z : P, ‖H_grad (t, z)‖ ^ 2 ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hH_sq_t (Eventually.of_forall fun _ => sq_nonneg _)).symm
      dsimp only [I_at]
      rw [hf_eq, hlint_eq, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num),
        ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))]
    have hlsi := conditional_gaussian_lsi hZ hf_mt hf0_t hf_mass_t hwg_f hH_mem_t
    obtain ⟨_hW_ne, _hWv_int_t, hkl_ne_t, hHWI_t⟩ :=
      conditional_gaussian_hwi hZ hf_mt hf0_t hf_mass_t hwg_f hH_mem_t
    have hν_eq_f : (ν ts : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (f (t, z))) :=
      ((hd.2.2.1 t).2.2).symm
    have hfst_eq : (ν ts : Measure P).fst = ((ν ts).map Prod.fst : Measure V) := by
      rw [ProbabilityMeasure.toMeasure_map]; rfl
    have hsplit : klDiv (ν ts : Measure P) μ =
        klDiv ((ν ts).map Prod.fst : Measure V) μ_X +
          klDiv (ν ts : Measure P) ((ν ts : Measure P).fst.prod κ_v) := by
      have := klDiv_prod_eq_fst_add (ν := (ν ts : Measure P)) (μ := μ_X) (κ := κ_v)
      rwa [hfst_eq] at this
    have hHv_eq : H_v_ext t = (klDiv (ν ts : Measure P) ((ν ts : Measure P).fst.prod κ_v)).toReal := by
      dsimp only [H_v_ext]
      have h1 := (hkl_finite ts).1
      have h2 := (hkl_finite ts).2
      have h3 : klDiv (ν ts : Measure P) ((ν ts : Measure P).fst.prod κ_v) ≠ ⊤ := by
        have h3a := hlsi.1
        change klDiv (μ.withDensity fun z => ENNReal.ofReal (f (t, z)))
          ((μ.withDensity fun z => ENNReal.ofReal (f (t, z))).fst.prod κ_v) ≠ ⊤ at h3a
        rwa [← hν_eq_f] at h3a
      rw [hsplit, ENNReal.toReal_add h2 h3]
      ring
    have hHv_nn : 0 ≤ H_v_ext t := by rw [hHv_eq]; exact ENNReal.toReal_nonneg
    have hHv_lsi : H_v_ext t ≤ (1 / 2 : ℝ) * I_at t := by
      have hle := hlsi.2
      rw [← hν_eq_f] at hle
      rw [hHv_eq, hI_eq_t]
      linarith
    have hHv_hwi : H_v_ext t ≤ Real.sqrt (Wv_sq_at t) * Real.sqrt (I_at t) - (1 / 2 : ℝ) * Wv_sq_at t := by
      have hle := hHWI_t
      change (klDiv (μ.withDensity fun z => ENNReal.ofReal (f (t, z)))
        ((μ.withDensity fun z => ENNReal.ofReal (f (t, z))).fst.prod κ_v)).toReal ≤
          Real.sqrt (Wv_sq_at t) * Real.sqrt (4 * ∫ z : P, ‖H_grad (t, z)‖ ^ 2 ∂μ) -
            (1 / 2 : ℝ) * Wv_sq_at t at hle
      rwa [← hν_eq_f, ← hHv_eq, ← hI_eq_t] at hle
    have hWv_nn : 0 ≤ Wv_sq_at t :=
      integral_nonneg fun x => mul_nonneg (integral_nonneg fun _ => hf0 _) (sq_nonneg _)
    have hWv_le : Wv_sq_at t ≤ 4 * I_at t := by
      have h1 : (1 / 2 : ℝ) * Wv_sq_at t ≤ Real.sqrt (Wv_sq_at t) * Real.sqrt (I_at t) := by
        linarith [hHv_nn, hHv_hwi]
      have hI_nn : 0 ≤ I_at t := ENNReal.toReal_nonneg
      by_cases hW0 : Wv_sq_at t = 0
      · rw [hW0]; positivity
      · have hW_pos : 0 < Wv_sq_at t := lt_of_le_of_ne hWv_nn (Ne.symm hW0)
        have hsq_pos : 0 < Real.sqrt (Wv_sq_at t) := Real.sqrt_pos.mpr hW_pos
        have h2 : (1 / 2 : ℝ) * Real.sqrt (Wv_sq_at t) ≤ Real.sqrt (I_at t) := by
          have hmul : (1 / 2 : ℝ) * Real.sqrt (Wv_sq_at t) * Real.sqrt (Wv_sq_at t) ≤
              Real.sqrt (I_at t) * Real.sqrt (Wv_sq_at t) := by
            rw [mul_assoc, Real.mul_self_sqrt hWv_nn]; linarith
          exact le_of_mul_le_mul_right hmul hsq_pos
        have h3 : Real.sqrt (Wv_sq_at t) ^ 2 ≤ (2 * Real.sqrt (I_at t)) ^ 2 :=
          pow_le_pow_left₀ hsq_pos.le (by linarith) 2
        rw [Real.sq_sqrt hWv_nn, mul_pow, Real.sq_sqrt hI_nn] at h3
        linarith
    exact ⟨hHv_nn, hHv_lsi, hWv_nn, hWv_le, hHv_hwi⟩
  have hWv_int : IntegrableOn Wv_sq_at (Ioo 0 T) volume := by
    refine (hI_int.const_mul 4).mono' hWv_meas.aestronglyMeasurable ?_
    filter_upwards [hpt_all] with t ht
    rw [Real.norm_of_nonneg ht.2.2.1]
    exact ht.2.2.2.1
  have hHv_int : IntegrableOn H_v_ext (Ioo 0 T) volume := by
    refine (hI_int.const_mul (1 / 2 : ℝ)).mono' hHv_meas.aestronglyMeasurable ?_
    filter_upwards [hpt_all] with t ht
    rw [Real.norm_of_nonneg ht.1]
    exact ht.2.1
  have havg_lsi : (∫ t in Ioo 0 T, H_v_ext t) / T ≤ (1 / 2 : ℝ) * ((∫ t in Ioo 0 T, I_at t) / T) := by
    have hle := integral_mono_ae hHv_int (hI_int.const_mul (1 / 2 : ℝ))
      (hpt_all.mono fun _ ht => ht.2.1)
    rw [integral_const_mul] at hle
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hle hT.le
  obtain ⟨hcross_int, hcs⟩ := integral_mul_le_sqrt_mul_sqrt_gen (μ := τ)
    (fun t => Real.sqrt_nonneg (Wv_sq_at t))
    (fun t => Real.sqrt_nonneg (I_at t))
    (Real.continuous_sqrt.comp_aestronglyMeasurable hWv_int.aestronglyMeasurable)
    (Real.continuous_sqrt.comp_aestronglyMeasurable hI_int.aestronglyMeasurable)
    (hWv_int.congr (hpt_all.mono fun t ht => (Real.sq_sqrt ht.2.2.1).symm))
    (hI_int.congr (Eventually.of_forall fun t => (Real.sq_sqrt ENNReal.toReal_nonneg).symm))
  have havg_hwi : (∫ t in Ioo 0 T, H_v_ext t) / T ≤
      Real.sqrt ((∫ t in Ioo 0 T, Wv_sq_at t) / T) *
        Real.sqrt ((∫ t in Ioo 0 T, I_at t) / T) -
      (1 / 2 : ℝ) * ((∫ t in Ioo 0 T, Wv_sq_at t) / T) := by
    have hle := integral_mono_ae hHv_int (hcross_int.sub (hWv_int.const_mul (1 / 2 : ℝ)))
      (hpt_all.mono fun _ ht => ht.2.2.2.2)
    change _ ≤ ∫ t in Ioo 0 T, Real.sqrt (Wv_sq_at t) * Real.sqrt (I_at t) - (1 / 2 : ℝ) * Wv_sq_at t at hle
    rw [integral_sub hcross_int (hWv_int.const_mul (1 / 2 : ℝ)), integral_const_mul] at hle
    have hW_sq : (∫ t in Ioo 0 T, Real.sqrt (Wv_sq_at t) ^ 2) = ∫ t in Ioo 0 T, Wv_sq_at t :=
      integral_congr_ae (hpt_all.mono fun t ht => Real.sq_sqrt ht.2.2.1)
    have hI_sq : (∫ t in Ioo 0 T, Real.sqrt (I_at t) ^ 2) = ∫ t in Ioo 0 T, I_at t :=
      integral_congr_ae (Eventually.of_forall fun t => Real.sq_sqrt ENNReal.toReal_nonneg)
    rw [hW_sq, hI_sq] at hcs
    have hW_nn : 0 ≤ ∫ t in Ioo 0 T, Wv_sq_at t :=
      integral_nonneg fun _ => integral_nonneg fun _ => mul_nonneg (integral_nonneg fun _ => hf0 _) (sq_nonneg _)
    have hI_nn : 0 ≤ ∫ t in Ioo 0 T, I_at t := integral_nonneg fun _ => ENNReal.toReal_nonneg
    have hdiv := div_le_div_of_nonneg_right (hle.trans (sub_le_sub_right hcs _)) hT.le
    have hrw : Real.sqrt (∫ t in Ioo 0 T, Wv_sq_at t) * Real.sqrt (∫ t in Ioo 0 T, I_at t) / T =
        Real.sqrt ((∫ t in Ioo 0 T, Wv_sq_at t) / T) *
          Real.sqrt ((∫ t in Ioo 0 T, I_at t) / T) := by
      rw [Real.sqrt_div hW_nn, Real.sqrt_div hI_nn]
      have hT_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
      field_simp [hT_ne]
      rw [Real.sq_sqrt hT.le]
    rw [sub_div, mul_div_assoc (1 / 2 : ℝ)] at hdiv
    dsimp only [τ] at hdiv
    linarith [hdiv, hrw]
  exact ⟨hWv_meas, hWv_int, hI_int, hHv_int, hI_eq_tot, hpt_all, havg_lsi, havg_hwi⟩

end ActionAndVelocityBounds

section SpaceTimeHWITheorems

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P
local notation "Phase" => WithLp 2 (V × V)

/-- **Theorem 4.5** (`thm:comparator-hwi`): Space-time HWI inequality with a general
spatial comparison measure `σ ∈ P₂(ℝᵈ)` of finite entropy relative to `μ_X`. -/
theorem space_time_hwi_comparator
    (T : ℝ) (hT : 0 < T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (K : ℝ)
    (hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v) :
    let μ_X : Measure V := gibbsMeasure volume U hZ
    let μ : Measure P := μ_X.prod (stdGaussian V)
    let τ : Measure ℝ := (ENNReal.ofReal T)⁻¹ • volume.restrict (Ioo 0 T)
    ∀ (_hμ2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂μ) < ⊤)
      (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
      (hg0 : ∀ s, ∀ᵐ z ∂μ, 0 ≤ g s z)
      (hmass : ∀ s, (∫ z, g s z ∂μ) = 1)
      (_hν : ∀ s, (ν s : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (g s z)))
      (_hinitial2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
        ∂(ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)) < ⊤)
      (_hinitialEntropy : klDiv (ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P) μ < ⊤)
      (_hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
        (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))
        ∂volume.restrict (Ioo 0 T)) < ⊤),
    let κ : Kernel ℝ P := probabilityCurveKernel hT.le ν
    let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : Z → ℝ := fun p => w p.2 * f p
    let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    let J_curr : (Z → V) → Z → Z := fun W p =>
      (ρ p, (ρ p • p.2.2, -ρ p • gradient U p.2.1 + w p.2 • W p))
    let Admissible : (Z → V) → Prop := fun W =>
      Measurable W ∧ LocallyIntegrableOn (J_curr W) Ω volume ∧
        ∀ φ : 𝓓(Ω, ℝ), (∫ p in Ω, fderiv ℝ φ p (J_curr W p)) = 0
    let Action : (Z → V) → ℝ≥0∞ := fun W =>
      (ENNReal.ofReal T)⁻¹ * ∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ ∂volume.restrict (Ioo 0 T)
    let A_T : ℝ≥0∞ := ⨅ (W : Z → V) (_ : Admissible W), Action W
    let I_v_T : ℝ := ((∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
      (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))
      ∂volume.restrict (Ioo 0 T)).toReal) / T
    let q_f : ℝ → V → ℝ := fun t x => ∫ v, f (t, (x, v)) ∂stdGaussian V
    let h_f : ℝ → P → ℝ := fun t p => if q_f t p.1 = 0 then 1 else f (t, p) / q_f t p.1
    let η_tx : ℝ → V → ProbabilityMeasure V := fun t x =>
      ⟨(stdGaussian V).withDensity (fun v => ENNReal.ofReal (h_f t (x, v))),
        isProbabilityMeasure_withDensity_ofReal
          (Eventually.of_forall fun v =>
            conditional_density_nonneg (g := fun q : V × V => f (t, q))
              (fun _ => ENNReal.toReal_nonneg) (x, v))
          (integral_conditional_density (g := fun q : V × V => f (t, q)) x)⟩
    let Wv_sq_at : ℝ → ℝ := fun t =>
      ∫ x : V, q_f t x * (wasserstein 2 (η_tx t x) ⟨stdGaussian V, inferInstance⟩).toReal ^ 2 ∂μ_X
    let W_v_T_sq : ℝ := (∫ t in Ioo 0 T, Wv_sq_at t) / T
    (∃ W₀ : Z → V, Admissible W₀ ∧ Action W₀ < ⊤) →
    ∀ (σ : ProbabilityMeasure V)
      (_hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
      (_hσ_ent : klDiv (σ : Measure V) μ_X ≠ ⊤),
      (∃ T_opt : Icc 0 T → V → V,
        ∀ t : Icc 0 T, Measurable (T_opt t) ∧
          ((ν t).map Prod.fst : Measure V).map (T_opt t) = (σ : Measure V) ∧
          (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure V)) =
            transportCost 2 ((ν t).map Prod.fst) σ) ∧
      ∀ (T_opt : Icc 0 T → V → V)
        (_hT_meas : ∀ t : Icc 0 T, Measurable (T_opt t))
        (_hT_push : ∀ t : Icc 0 T, ((ν t).map Prod.fst : Measure V).map (T_opt t) = (σ : Measure V))
        (_hT_opt : ∀ t : Icc 0 T,
          (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure V)) =
            transportCost 2 ((ν t).map Prod.fst) σ),
        let C : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t z.1⟫ ∂(ν t : Measure P)
        let W_x_σ_T_sq : ℝ :=
          (∫ t in Ioo 0 T, (transportCost 2 ((ν (projIcc 0 T hT.le t)).map Prod.fst) σ).toReal) / T
        Continuous C ∧
        klDiv (τ ⊗ₘ κ) (τ.prod μ) < ⊤ ∧
        (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal =
          (∫ t in (0 : ℝ)..T, (klDiv (ν (projIcc 0 T hT.le t) : Measure P) μ).toReal) / T ∧
        A_T < ⊤ ∧
        IntegrableOn Wv_sq_at (Ioo 0 T) volume ∧
        IntegrableOn (fun t => (transportCost 2 ((ν (projIcc 0 T hT.le t)).map Prod.fst) σ).toReal)
          (Ioo 0 T) volume ∧
        (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal - (klDiv (σ : Measure V) μ_X).toReal ≤
          (C ⟨0, ⟨le_rfl, hT.le⟩⟩ - C ⟨T, ⟨hT.le, le_rfl⟩⟩) / T +
            Real.sqrt W_x_σ_T_sq * Real.sqrt A_T.toReal +
            3 * Real.sqrt W_v_T_sq * Real.sqrt I_v_T -
            (K / 2 : ℝ) * W_x_σ_T_sq - (3 / 2 : ℝ) * W_v_T_sq := by
  intro μ_X μ τ hμ2 ν g hg0 hmass hν hinitial2 hinitialEntropy hFisher
    κ f w ρ Ω J_curr Admissible Action A_T I_v_T q_f h_f η_tx Wv_sq_at W_v_T_sq
    ⟨W₀, hW₀_adm, hW₀_act⟩ σ hσ2 hσ_ent
  have hW₀_ctrl : (∫⁻ t, ∫⁻ z, (‖W₀ (t, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ ∂volume.restrict (Ioo 0 T)) < ⊤ := by
    have hT_pos_enn : (0 : ℝ≥0∞) < ENNReal.ofReal T := ENNReal.ofReal_pos.mpr hT
    have h1 := hW₀_act
    dsimp only [Action] at h1
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)] at h1
    exact lt_irrefl ⊤ h1
  have hcomp₀ := finite_action_comparison T hT.le U hU hZ K hHessian hμ2 ν g hg0 hmass hν
    hinitial2 hinitialEntropy W₀ hW₀_adm.1 hW₀_ctrl hFisher ⟨hW₀_adm.2.1, hW₀_adm.2.2⟩
  have hcomp_σ₀ := hcomp₀.2.2 σ hσ2 hσ_ent
  obtain ⟨T_opt_ex, hT_opt_ex⟩ := hcomp_σ₀.1
  have hmain_ex := hcomp_σ₀.2 T_opt_ex
    (fun t => (hT_opt_ex t).1)
    (fun t => (hT_opt_ex t).2.1)
    (fun t => (hT_opt_ex t).2.2)
  have hkl_finite : ∀ s : Icc 0 T,
      klDiv (ν s : Measure P) μ ≠ ⊤ ∧ klDiv ((ν s).map Prod.fst : Measure V) μ_X ≠ ⊤ :=
    hmain_ex.2.2.2.2.2.2.1
  have hvel := avg_velocity_entropy_hwi_and_lsi T hT U hU hZ ν g hg0 hmass hν hFisher hkl_finite
  refine ⟨hcomp_σ₀.1, fun T_opt hT_meas hT_push hT_opt => ?_⟩
  have hmain₀ := hcomp_σ₀.2 T_opt hT_meas hT_push hT_opt
  let C : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t z.1⟫ ∂(ν t : Measure P)
  let W_x_σ_T_sq : ℝ :=
    (∫ t in Ioo 0 T, (transportCost 2 ((ν (projIcc 0 T hT.le t)).map Prod.fst) σ).toReal) / T
  have hac (s : Icc 0 T) : (ν s : Measure P) ≪ μ := by
    rw [hν]; exact withDensity_absolutelyContinuous _ _
  have hfinite_s (s : Icc 0 T) : klDiv (ν s : Measure P) μ < ⊤ :=
    (hkl_finite s).1.lt_top
  have hspace_kl : klDiv (τ ⊗ₘ κ) (τ.prod μ) < ⊤ ∧
      (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal =
        (∫ t in (0 : ℝ)..T, (klDiv (ν (projIcc 0 T hT.le t) : Measure P) μ).toReal) / T := by
    have hI : IntervalIntegrable
        (fun t => (klDiv (ν (projIcc 0 T hT.le t) : Measure P) μ).toReal) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hmain₀.2.2.2.2.2.2.2.1.1
    exact narrow_curve_spacetime_klDiv_eq_average hT ν μ hac hfinite_s hI
  have hWx_int : IntegrableOn (fun t =>
      (transportCost 2 ((ν (projIcc 0 T hT.le t)).map Prod.fst) σ).toReal) (Ioo 0 T) volume := by
    have hD_cont := hmain₀.1
    have h2 : Continuous (fun s : Icc 0 T => (transportCost 2 ((ν s).map Prod.fst) σ).toReal) := by
      have heq : (fun s : Icc 0 T => (transportCost 2 ((ν s).map Prod.fst) σ).toReal) =
          fun s : Icc 0 T => 2 * ((1 / 2 : ℝ) * (transportCost 2 ((ν s).map Prod.fst) σ).toReal) := by
        funext s; ring
      rw [heq]; exact continuous_const.mul hD_cont
    exact (h2.comp continuous_projIcc).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hfor_all_W : ∀ W : Z → V, Admissible W → Action W < ⊤ →
      (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal - (klDiv (σ : Measure V) μ_X).toReal ≤
        (C ⟨0, ⟨le_rfl, hT.le⟩⟩ - C ⟨T, ⟨hT.le, le_rfl⟩⟩) / T +
          Real.sqrt W_x_σ_T_sq * Real.sqrt (Action W).toReal +
          3 * Real.sqrt W_v_T_sq * Real.sqrt I_v_T -
          (K / 2 : ℝ) * W_x_σ_T_sq - (3 / 2 : ℝ) * W_v_T_sq := by
    intro W hW_adm hW_act
    have hW_ctrl : (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ ∂volume.restrict (Ioo 0 T)) < ⊤ := by
      have h1 := hW_act
      dsimp only [Action] at h1
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)] at h1
      exact lt_irrefl ⊤ h1
    have hcompW := finite_action_comparison T hT.le U hU hZ K hHessian hμ2 ν g hg0 hmass hν
      hinitial2 hinitialEntropy W hW_adm.1 hW_ctrl hFisher ⟨hW_adm.2.1, hW_adm.2.2⟩
    have hmainW := (hcompW.2.2 σ hσ2 hσ_ent).2 T_opt hT_meas hT_push hT_opt
    let D_ext : ℝ → ℝ := fun t =>
      (1 / 2 : ℝ) * (transportCost 2 ((ν (projIcc 0 T hT.le t)).map Prod.fst) σ).toReal
    let C_ext : ℝ → ℝ := fun t => C (projIcc 0 T hT.le t)
    let H_tot_ext : ℝ → ℝ := fun t => (klDiv (ν (projIcc 0 T hT.le t) : Measure P) μ).toReal
    let H_x_ext : ℝ → ℝ := fun t =>
      (klDiv ((ν (projIcc 0 T hT.le t)).map Prod.fst : Measure V) μ_X).toReal
    let H_v_ext : ℝ → ℝ := fun t => H_tot_ext t - H_x_ext t
    let H_σ : ℝ := (klDiv (σ : Measure V) μ_X).toReal
    let Ctrl_ext : ℝ → ℝ := fun t =>
      ∫ z : P, ⟪W (t, z), z.1 - T_opt (projIcc 0 T hT.le t) z.1⟫ ∂μ
    let f_int : ℝ → ℝ := fun t =>
      (3 * H_v_ext t + Ctrl_ext t) - (H_tot_ext t - H_σ + K * D_ext t)
    have hf_int : IntegrableOn f_int (Ioo 0 T) volume := by
      have _ : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
      have hi_tot := hmainW.2.2.2.2.2.2.2.1.1
      have hi_v := hmainW.2.2.2.2.2.2.2.1.2.2.1
      have hi_ctrl := hmainW.2.2.2.2.2.2.2.1.2.2.2
      have hi_D := hWx_int.const_mul (1 / 2 : ℝ)
      have hi_σ : IntegrableOn (fun _ : ℝ => H_σ) (Ioo 0 T) volume :=
        integrable_const (μ := volume.restrict (Ioo 0 T)) H_σ
      exact ((hi_v.const_mul 3).add hi_ctrl).sub (((hi_tot.sub hi_σ).add (hi_D.const_mul K)))
    have hC_cont_on : ContinuousOn C_ext (Icc 0 T) :=
      (hmainW.2.1.comp continuous_projIcc).continuousOn
    have hdist_f : ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
        (∀ t, 0 ≤ η t) → -(∫ t in Ioo 0 T, C_ext t * deriv η t) ≤ ∫ t in Ioo 0 T, f_int t * η t := by
      intro η hη2 hη_hc hη_ts hη_nn
      have _ : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
      have hd := (hmainW.2.2.2.2.2.2.2.2.2 η hη2 hη_hc hη_ts hη_nn).2
      change (-∫ t in Ioo 0 T, C_ext t * deriv η t) +
          ∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t ≤
        ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t at hd
      have hi_σ : IntegrableOn (fun _ : ℝ => H_σ) (Ioo 0 T) volume :=
        integrable_const (μ := volume.restrict (Ioo 0 T)) H_σ
      have hi_1 : IntegrableOn (fun t => (H_tot_ext t - H_σ + K * D_ext t) * η t) (Ioo 0 T) volume := by
        obtain ⟨M, hM⟩ := hη_hc.isCompact.bddAbove_image hη2.continuous.abs.continuousOn
        have hM_nn : 0 ≤ max M 0 := le_max_right _ _
        refine ((hmainW.2.2.2.2.2.2.2.1.1.sub hi_σ).add
          ((hWx_int.const_mul (1 / 2 : ℝ)).const_mul K)).norm.const_mul (max M 0) |>.mono' ?_ ?_
        · exact ((hmainW.2.2.2.2.2.2.2.1.1.sub hi_σ).add
            ((hWx_int.const_mul (1 / 2 : ℝ)).const_mul K)).aestronglyMeasurable.mul
            hη2.continuous.measurable.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
          rw [norm_mul]
          have hη_bd : ‖η t‖ ≤ max M 0 := by
            by_cases htm : t ∈ tsupport η
            · exact (hM ⟨t, htm, rfl⟩).trans (le_max_left _ _)
            · rw [image_eq_zero_of_notMem_tsupport htm, norm_zero]; exact hM_nn
          exact (mul_le_mul_of_nonneg_left hη_bd (norm_nonneg _)).trans_eq (mul_comm _ _)
      have hi_2 : IntegrableOn (fun t => (3 * H_v_ext t + Ctrl_ext t) * η t) (Ioo 0 T) volume := by
        obtain ⟨M, hM⟩ := hη_hc.isCompact.bddAbove_image hη2.continuous.abs.continuousOn
        have hM_nn : 0 ≤ max M 0 := le_max_right _ _
        refine ((hmainW.2.2.2.2.2.2.2.1.2.2.1.const_mul 3).add
          hmainW.2.2.2.2.2.2.2.1.2.2.2).norm.const_mul (max M 0) |>.mono' ?_ ?_
        · exact ((hmainW.2.2.2.2.2.2.2.1.2.2.1.const_mul 3).add
            hmainW.2.2.2.2.2.2.2.1.2.2.2).aestronglyMeasurable.mul
            hη2.continuous.measurable.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
          rw [norm_mul]
          have hη_bd : ‖η t‖ ≤ max M 0 := by
            by_cases htm : t ∈ tsupport η
            · exact (hM ⟨t, htm, rfl⟩).trans (le_max_left _ _)
            · rw [image_eq_zero_of_notMem_tsupport htm, norm_zero]; exact hM_nn
          exact (mul_le_mul_of_nonneg_left hη_bd (norm_nonneg _)).trans_eq (mul_comm _ _)
      have heq_sub : (fun t => f_int t * η t) =
          fun t => (3 * H_v_ext t + Ctrl_ext t) * η t - (H_tot_ext t - H_σ + K * D_ext t) * η t := by
        funext t; dsimp only [f_int]; ring
      rw [heq_sub, integral_sub hi_2 hi_1]
      linarith
    have hint_diff := integrated_comparison_of_distributional hT hC_cont_on hf_int hdist_f
    have hCT_C0 : C_ext T - C_ext 0 = C ⟨T, ⟨hT.le, le_rfl⟩⟩ - C ⟨0, ⟨le_rfl, hT.le⟩⟩ := by
      dsimp only [C_ext]
      rw [projIcc_of_mem hT.le ⟨hT.le, le_rfl⟩, projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩]
    rw [hCT_C0] at hint_diff
    have hf_int_eq : (∫ t in Ioo 0 T, f_int t) =
        3 * (∫ t in Ioo 0 T, H_v_ext t) + (∫ t in Ioo 0 T, Ctrl_ext t) -
          (∫ t in Ioo 0 T, H_tot_ext t) + T * H_σ -
          (K / 2 : ℝ) * (∫ t in Ioo 0 T, (transportCost 2 ((ν (projIcc 0 T hT.le t)).map Prod.fst) σ).toReal) := by
      have hi_tot : IntegrableOn H_tot_ext (Ioo 0 T) volume := hmainW.2.2.2.2.2.2.2.1.1
      have hi_v : IntegrableOn H_v_ext (Ioo 0 T) volume := hmainW.2.2.2.2.2.2.2.1.2.2.1
      have hi_ctrl : IntegrableOn Ctrl_ext (Ioo 0 T) volume := hmainW.2.2.2.2.2.2.2.1.2.2.2
      have _ : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
      have hi_σ : IntegrableOn (fun _ : ℝ => H_σ) (Ioo 0 T) volume :=
        integrable_const (μ := volume.restrict (Ioo 0 T)) H_σ
      have hi_KD : IntegrableOn (fun t => K * D_ext t) (Ioo 0 T) volume :=
        (hWx_int.const_mul (1 / 2 : ℝ)).const_mul K
      have hi_sub : IntegrableOn (fun t => H_tot_ext t - H_σ) (Ioo 0 T) volume :=
        hi_tot.sub hi_σ
      have hi_lhs : IntegrableOn (fun t => 3 * H_v_ext t + Ctrl_ext t) (Ioo 0 T) volume :=
        (hi_v.const_mul 3).add hi_ctrl
      have hi_rhs : IntegrableOn (fun t => H_tot_ext t - H_σ + K * D_ext t) (Ioo 0 T) volume :=
        hi_sub.add hi_KD
      change (∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) - (H_tot_ext t - H_σ + K * D_ext t)) = _
      rw [integral_sub hi_lhs hi_rhs,
        integral_add (hi_v.const_mul 3) hi_ctrl,
        integral_add hi_sub hi_KD,
        integral_sub hi_tot hi_σ,
        integral_const_mul, integral_const_mul, setIntegral_const]
      have hvol : (volume.real (Ioo 0 T)) = T := by
        simp [Real.volume_real_Ioo_of_le hT.le]
      have hD_eq : (∫ t in Ioo 0 T, D_ext t) =
          (1 / 2 : ℝ) * ∫ t in Ioo 0 T, (transportCost 2 ((ν (projIcc 0 T hT.le t)).map Prod.fst) σ).toReal := by
        simpa only [D_ext] using integral_const_mul (1 / 2 : ℝ) _
      rw [hvol, hD_eq, smul_eq_mul]
      ring
    have hdiv := div_le_div_of_nonneg_right (hint_diff.trans_eq hf_int_eq) hT.le
    have htot_avg : (∫ t in Ioo 0 T, H_tot_ext t) / T = (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal := by
      rw [hspace_kl.2, intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    have hCtrl_bd := abs_ctrl_le_sqrt_transportCost_mul_action T hT U hZ ν g hg0 hmass hν
      hcompW.1.1 W hW_adm.1 hW_ctrl σ hσ2 T_opt hT_meas hT_push hT_opt hmainW.1
      hmainW.2.2.2.2.2.2.2.1.2.2.2
    have hAct_eq : (∫ t in Ioo 0 T, (∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ).toReal) / T = (Action W).toReal := by
      rw [hCtrl_bd.2.2.2.1]
      dsimp only [Action]
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hT.le, inv_mul_eq_div]
    have hCtrl_avg : (∫ t in Ioo 0 T, Ctrl_ext t) / T ≤
        Real.sqrt W_x_σ_T_sq * Real.sqrt (Action W).toReal := by
      have h1 := hCtrl_bd.2.2.2.2.2
      dsimp only at h1
      change (∫ t in Ioo 0 T, Ctrl_ext t) / T ≤ Real.sqrt W_x_σ_T_sq * Real.sqrt _ at h1
      rwa [hAct_eq] at h1
    have hvel_avg : 3 * ((∫ t in Ioo 0 T, H_v_ext t) / T) ≤
        3 * Real.sqrt W_v_T_sq * Real.sqrt I_v_T - (3 / 2 : ℝ) * W_v_T_sq := by
      have h1 := hvel.2.2.2.2.2.2.2
      have hI_rw : (∫ t in Ioo 0 T, (velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
          (hg0 _) (hmass _)).toReal) / T = I_v_T := by
        rw [hvel.2.2.2.2.1]
      rw [hI_rw] at h1
      linarith
    rw [sub_div, sub_div, add_div, sub_div, add_div, mul_div_cancel_left₀ _ hT.ne',
      mul_div_assoc, mul_div_assoc] at hdiv
    change C ⟨T, ⟨hT.le, le_rfl⟩⟩ / T - C ⟨0, ⟨le_rfl, hT.le⟩⟩ / T ≤
      3 * ((∫ t in Ioo 0 T, H_v_ext t) / T) + (∫ t in Ioo 0 T, Ctrl_ext t) / T -
        (∫ t in Ioo 0 T, H_tot_ext t) / T + H_σ - (K / 2 : ℝ) * W_x_σ_T_sq at hdiv
    rw [sub_div]
    linarith [hdiv, htot_avg, hCtrl_avg, hvel_avg]
  have hinf := le_of_forall_admissible_control_le (P_adm := Admissible) (J := Action)
    (F := fun a : ℝ => (C ⟨0, ⟨le_rfl, hT.le⟩⟩ - C ⟨T, ⟨hT.le, le_rfl⟩⟩) / T +
      Real.sqrt W_x_σ_T_sq * Real.sqrt a +
      3 * Real.sqrt W_v_T_sq * Real.sqrt I_v_T -
      (K / 2 : ℝ) * W_x_σ_T_sq - (3 / 2 : ℝ) * W_v_T_sq)
    ⟨W₀, hW₀_adm, hW₀_act⟩
    (fun a _ b _ hab => by
      have hsq : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
      nlinarith [Real.sqrt_nonneg W_x_σ_T_sq])
    (by fun_prop)
    hfor_all_W
  exact ⟨hmain₀.2.1, hspace_kl.1, hspace_kl.2, hinf.1, hvel.2.1, hWx_int, hinf.2⟩

/-- **Theorem 1.1** (`thm:main-hwi`): Space-time HWI inequality with the equilibrium
spatial reference measure `μ_X`, including closed-time `W₂` continuity, finite
entropy at all closed times, and continuous Wasserstein current `C_{μ_X}`. -/
theorem space_time_hwi
    (T : ℝ) (hT : 0 < T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (K : ℝ)
    (hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v) :
    let μ_X : Measure V := gibbsMeasure volume U hZ
    let μ : Measure P := μ_X.prod (stdGaussian V)
    let τ : Measure ℝ := (ENNReal.ofReal T)⁻¹ • volume.restrict (Ioo 0 T)
    ∀ (_hμ2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂μ) < ⊤)
      (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
      (hg0 : ∀ s, ∀ᵐ z ∂μ, 0 ≤ g s z)
      (hmass : ∀ s, (∫ z, g s z ∂μ) = 1)
      (_hν : ∀ s, (ν s : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (g s z)))
      (_hinitial2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
        ∂(ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)) < ⊤)
      (_hinitialEntropy : klDiv (ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P) μ < ⊤)
      (_hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
        (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))
        ∂volume.restrict (Ioo 0 T)) < ⊤),
    let κ : Kernel ℝ P := probabilityCurveKernel hT.le ν
    let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : Z → ℝ := fun p => w p.2 * f p
    let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    let J_curr : (Z → V) → Z → Z := fun W p =>
      (ρ p, (ρ p • p.2.2, -ρ p • gradient U p.2.1 + w p.2 • W p))
    let Admissible : (Z → V) → Prop := fun W =>
      Measurable W ∧ LocallyIntegrableOn (J_curr W) Ω volume ∧
        ∀ φ : 𝓓(Ω, ℝ), (∫ p in Ω, fderiv ℝ φ p (J_curr W p)) = 0
    let Action : (Z → V) → ℝ≥0∞ := fun W =>
      (ENNReal.ofReal T)⁻¹ * ∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ ∂volume.restrict (Ioo 0 T)
    let A_T : ℝ≥0∞ := ⨅ (W : Z → V) (_ : Admissible W), Action W
    let I_v_T : ℝ := ((∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
      (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))
      ∂volume.restrict (Ioo 0 T)).toReal) / T
    let q_f : ℝ → V → ℝ := fun t x => ∫ v, f (t, (x, v)) ∂stdGaussian V
    let h_f : ℝ → P → ℝ := fun t p => if q_f t p.1 = 0 then 1 else f (t, p) / q_f t p.1
    let η_tx : ℝ → V → ProbabilityMeasure V := fun t x =>
      ⟨(stdGaussian V).withDensity (fun v => ENNReal.ofReal (h_f t (x, v))),
        isProbabilityMeasure_withDensity_ofReal
          (Eventually.of_forall fun v =>
            conditional_density_nonneg (g := fun q : V × V => f (t, q))
              (fun _ => ENNReal.toReal_nonneg) (x, v))
          (integral_conditional_density (g := fun q : V × V => f (t, q)) x)⟩
    let Wv_sq_at : ℝ → ℝ := fun t =>
      ∫ x : V, q_f t x * (wasserstein 2 (η_tx t x) ⟨stdGaussian V, inferInstance⟩).toReal ^ 2 ∂μ_X
    let W_v_T_sq : ℝ := (∫ t in Ioo 0 T, Wv_sq_at t) / T
    let μ_X_pm : ProbabilityMeasure V := ⟨μ_X, isProbabilityMeasure_gibbsMeasure hZ⟩
    (∃ W₀ : Z → V, Admissible W₀ ∧ Action W₀ < ⊤) →
    (let ν_lp : Icc 0 T → ProbabilityMeasure Phase := fun t => (ν t).map (WithLp.toLp 2);
      (∀ t : Icc 0 T, (∫⁻ z : Phase, ‖z‖ₑ ^ (2 : ℝ) ∂(ν_lp t : Measure Phase)) < ⊤) ∧
      (∀ t : Icc 0 T, Tendsto (fun s => wasserstein 2 (ν_lp s) (ν_lp t)) (𝓝 t) (𝓝 0))) ∧
    (∀ t ∈ Icc 0 T, klDiv (ν (projIcc 0 T hT.le t) : Measure P) μ < ⊤) ∧
    (∃ T_opt : Icc 0 T → V → V,
      ∀ t : Icc 0 T, Measurable (T_opt t) ∧
        ((ν t).map Prod.fst : Measure V).map (T_opt t) = μ_X ∧
        (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure V)) =
          transportCost 2 ((ν t).map Prod.fst) μ_X_pm) ∧
    ∀ (T_opt : Icc 0 T → V → V)
      (_hT_meas : ∀ t : Icc 0 T, Measurable (T_opt t))
      (_hT_push : ∀ t : Icc 0 T, ((ν t).map Prod.fst : Measure V).map (T_opt t) = μ_X)
      (_hT_opt : ∀ t : Icc 0 T,
        (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure V)) =
          transportCost 2 ((ν t).map Prod.fst) μ_X_pm),
      let C : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t z.1⟫ ∂(ν t : Measure P)
      let W_x_T_sq : ℝ :=
        (∫ t in Ioo 0 T, (transportCost 2 ((ν (projIcc 0 T hT.le t)).map Prod.fst) μ_X_pm).toReal) / T
      Continuous C ∧
      klDiv (τ ⊗ₘ κ) (τ.prod μ) < ⊤ ∧
      (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal =
        (∫ t in (0 : ℝ)..T, (klDiv (ν (projIcc 0 T hT.le t) : Measure P) μ).toReal) / T ∧
      A_T < ⊤ ∧
      IntegrableOn Wv_sq_at (Ioo 0 T) volume ∧
      IntegrableOn (fun t => (transportCost 2 ((ν (projIcc 0 T hT.le t)).map Prod.fst) μ_X_pm).toReal)
        (Ioo 0 T) volume ∧
      (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal ≤
        (C ⟨0, ⟨le_rfl, hT.le⟩⟩ - C ⟨T, ⟨hT.le, le_rfl⟩⟩) / T +
          Real.sqrt W_x_T_sq * Real.sqrt A_T.toReal +
          3 * Real.sqrt W_v_T_sq * Real.sqrt I_v_T -
          (K / 2 : ℝ) * W_x_T_sq - (3 / 2 : ℝ) * W_v_T_sq := by
  intro μ_X μ τ hμ2 ν g hg0 hmass hν hinitial2 hinitialEntropy hFisher
    κ f w ρ Ω J_curr Admissible Action A_T I_v_T q_f h_f η_tx Wv_sq_at W_v_T_sq μ_X_pm
    ⟨W₀, hW₀_adm, hW₀_act⟩
  have hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(μ_X_pm : Measure V)) < ⊤ := by
    change (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂μ_X) < ⊤
    have hfst : μ_X = μ.fst := (Measure.fst_prod (μ := μ_X) (ν := stdGaussian V)).symm
    rw [hfst, Measure.fst, lintegral_map (by fun_prop) measurable_fst]
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hμ2
    rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
  have hσ_ent : klDiv (μ_X_pm : Measure V) μ_X ≠ ⊤ := by
    change klDiv μ_X μ_X ≠ ⊤
    simp [klDiv_self]
  have hW₀_ctrl : (∫⁻ t, ∫⁻ z, (‖W₀ (t, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ ∂volume.restrict (Ioo 0 T)) < ⊤ := by
    have h1 := hW₀_act
    dsimp only [Action] at h1
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)] at h1
    exact lt_irrefl ⊤ h1
  have hcomp₀ := finite_action_comparison T hT.le U hU hZ K hHessian hμ2 ν g hg0 hmass hν
    hinitial2 hinitialEntropy W₀ hW₀_adm.1 hW₀_ctrl hFisher ⟨hW₀_adm.2.1, hW₀_adm.2.2⟩
  have hmain := space_time_hwi_comparator T hT U hU hZ K hHessian hμ2 ν g hg0 hmass hν
    hinitial2 hinitialEntropy hFisher ⟨W₀, hW₀_adm, hW₀_act⟩ μ_X_pm hσ2 hσ_ent
  have hkl_fin : ∀ t ∈ Icc 0 T, klDiv (ν (projIcc 0 T hT.le t) : Measure P) μ < ⊤ := by
    obtain ⟨T_opt_ex, hT_opt_ex⟩ := hmain.1
    have hmain_ex := (hcomp₀.2.2 μ_X_pm hσ2 hσ_ent).2 T_opt_ex
      (fun t => (hT_opt_ex t).1) (fun t => (hT_opt_ex t).2.1) (fun t => (hT_opt_ex t).2.2)
    intro t _
    exact (hmain_ex.2.2.2.2.2.2.1 (projIcc 0 T hT.le t)).1.lt_top
  refine ⟨hcomp₀.1, hkl_fin, hmain.1, fun T_opt hT_meas hT_push hT_opt => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hmain.2 T_opt hT_meas hT_push hT_opt
  have hkl0 : (klDiv (μ_X_pm : Measure V) μ_X).toReal = 0 := by
    change (klDiv μ_X μ_X).toReal = 0; simp [klDiv_self]
  rw [hkl0, sub_zero] at h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end SpaceTimeHWITheorems

end SpaceTimeHWI.Kinetic

end