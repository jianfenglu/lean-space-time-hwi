/-
Li--Lu, arXiv:2611.04831v2, Theorem 4.1 (`thm:weak`): finite-action comparison inequality.
-/
module

public import SpaceTimeHWI.Frozen.CompactRecovery
public import SpaceTimeHWI.Frozen.EntropyChain
public import SpaceTimeHWI.Frozen.Superposition
public import SpaceTimeHWI.Frozen.TransportStability
public import SpaceTimeHWI.Kinetic.CompactComparison
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import SpaceTimeHWI.Analysis.Semiconvex
import SpaceTimeHWI.Kinetic.CurveDensity
import SpaceTimeHWI.Probability.Gibbs
import SpaceTimeHWI.Probability.Marginal
import SpaceTimeHWI.Transport.MapUniqueness
import SpaceTimeHWI.Transport.OptimalPlanStability
import SpaceTimeHWI.Transport.PhaseDensity
import SpaceTimeHWI.Transport.QuadraticJointLaw
import SpaceTimeHWI.Transport.TotalVariationWasserstein
import SpaceTimeHWI.Transport.WassersteinMap
import SpaceTimeHWI.Transport.WassersteinMoment
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite-action comparison inequality (Theorem 4.1)

Proves Theorem 4.1 (`thm:weak`) of Li--Lu (`arXiv:2611.04831v2`) under the
exact finite-action assumptions:
1. Closed-time `W₂` continuity (`SpaceTimeHWI.Paper.superposition_controlled_paths`).
2. Entropy finiteness, absolute continuity, and the entropy chain rule on
   `[0, T]` (`SpaceTimeHWI.Paper.entropy_chain_rule`).
3. For every spatial comparator `σ ∈ P₂(ℝᵈ)` of finite entropy relative to `μ_X`:
   * existence and a.e.-uniqueness of optimal transport maps `T_opt t`;
   * `C¹([0, T])` regularity of `t ↦ D_σ(g_t)` with derivative `C_σ(g_t)` and
     bounded variation of `t ↦ C_σ(g_t)` on `[0, T]`;
   * both the second-order and first-order distributional forms of the
     finite-action comparison inequality on `(0, T)`, obtained by passing to
     the limit in Lemma 4.3 along Theorem A.7 (`compact_recovery`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt Metric
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Transport SpaceTimeHWI.Paper
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology Distributions

namespace SpaceTimeHWI.Kinetic

set_option autoImplicit false

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

section DistributionalBV

private lemma eVariationOn_neg (g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun t => -g t) s = eVariationOn g s := by
  dsimp only [eVariationOn]
  refine iSup_congr fun p => Finset.sum_congr rfl fun i _ => ?_
  exact edist_neg_neg (g (p.2.1 (i + 1))) (g (p.2.1 i))

private lemma eVariationOn_add_le (f g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun t => f t + g t) s ≤ eVariationOn f s + eVariationOn g s := by
  dsimp only [eVariationOn]
  refine iSup_le fun p => ?_
  calc ∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1)) + g (p.2.1 (i + 1)))
        (f (p.2.1 i) + g (p.2.1 i))
      ≤ ∑ i ∈ Finset.range p.1,
          (edist (f (p.2.1 (i + 1))) (f (p.2.1 i)) + edist (g (p.2.1 (i + 1))) (g (p.2.1 i))) :=
        Finset.sum_le_sum fun i _ => edist_add_add_le _ _ _ _
    _ = (∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1))) (f (p.2.1 i))) +
          (∑ i ∈ Finset.range p.1, edist (g (p.2.1 (i + 1))) (g (p.2.1 i))) :=
        Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
        add_le_add (le_iSup (fun q : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s } =>
          ∑ i ∈ Finset.range q.1, edist (f (q.2.1 (i + 1))) (f (q.2.1 i))) p)
          (le_iSup (fun q : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s } =>
          ∑ i ∈ Finset.range q.1, edist (g (q.2.1 (i + 1))) (g (q.2.1 i))) p)

private lemma boundedVariationOn_neg {g : ℝ → ℝ} {s : Set ℝ} (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun t => -g t) s := by
  simpa [BoundedVariationOn, eVariationOn_neg] using hg

private lemma boundedVariationOn_add {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun t => f t + g t) s :=
  ((eVariationOn_add_le f g s).trans_lt (ENNReal.add_lt_top.mpr ⟨hf.lt_top, hg.lt_top⟩)).ne

private lemma boundedVariationOn_sub {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun t => f t - g t) s := by
  simpa only [sub_eq_add_neg] using boundedVariationOn_add hf (boundedVariationOn_neg hg)

private lemma boundedVariationOn_congr {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : BoundedVariationOn f s) (heq : ∀ t ∈ s, g t = f t) :
    BoundedVariationOn g s := by
  have h : eVariationOn g s = eVariationOn f s := by
    unfold eVariationOn
    refine iSup_congr fun p => Finset.sum_congr rfl fun i _ => ?_
    rw [heq _ (p.2.2.2 (i + 1)), heq _ (p.2.2.2 i)]
  simpa [BoundedVariationOn, h] using hf

private lemma antitoneOn_boundedVariationOn {g : ℝ → ℝ} {s : Set ℝ} {C : ℝ}
    (hg : AntitoneOn g s) (hbd : ∀ t ∈ s, |g t| ≤ C) :
    BoundedVariationOn g s := by
  have hneg : BoundedVariationOn (fun t => -g t) s :=
    hg.neg.boundedVariationOn (C := C) fun t ht => by
      simpa only [abs_neg] using hbd t ht
  simpa only [neg_neg] using boundedVariationOn_neg hneg

private lemma boundedVariationOn_intervalIntegral {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T) volume) :
    BoundedVariationOn (fun t => ∫ r in (0 : ℝ)..t, f r) (Icc 0 T) := by
  let fp : ℝ → ℝ := fun r => max (f r) 0
  let fm : ℝ → ℝ := fun r => max (-f r) 0
  have hfp_int : IntegrableOn fp (Ioo 0 T) volume :=
    hf.norm.mono' (hf.aestronglyMeasurable.sup aestronglyMeasurable_const)
      (Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have hfm_int : IntegrableOn fm (Ioo 0 T) volume :=
    hf.norm.mono' (hf.aestronglyMeasurable.neg.sup aestronglyMeasurable_const)
      (Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs.mpr (Or.inr (le_refl _))) (abs_nonneg _))
  have hb_nonneg : ∀ {h : ℝ → ℝ}, (∀ r, 0 ≤ h r) → IntegrableOn h (Ioo 0 T) volume →
      BoundedVariationOn (fun t => ∫ r in (0 : ℝ)..t, h r) (Icc 0 T) := by
    intro h hh_nn hh_int
    have hii : IntervalIntegrable h volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).2 hh_int
    have hac : AbsolutelyContinuousOnInterval (fun t => ∫ r in (0 : ℝ)..t, h r) 0 T :=
      hii.absolutelyContinuousOnInterval_intervalIntegral (by simp [hT])
    have hcont : ContinuousOn (fun t => ∫ r in (0 : ℝ)..t, h r) (Icc 0 T) := by
      simpa only [uIcc_of_le hT] using hac.continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont.abs
    refine MonotoneOn.boundedVariationOn (C := max M 0) ?_ fun t ht =>
      (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    intro s hs t ht hst
    have his : IntervalIntegrable h volume 0 s := hii.mono_set (by
      rw [uIcc_of_le hT, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)
    have hit : IntervalIntegrable h volume 0 t := hii.mono_set (by
      rw [uIcc_of_le hT, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
    have hdiff : (∫ r in (0 : ℝ)..t, h r) - ∫ r in (0 : ℝ)..s, h r = ∫ r in s..t, h r :=
      intervalIntegral.integral_interval_sub_left hit his
    have hpos : 0 ≤ ∫ r in s..t, h r := intervalIntegral.integral_nonneg hst fun _ _ => hh_nn _
    linarith
  have hfp_bv := hb_nonneg (fun _ => le_max_right _ _) hfp_int
  have hfm_bv := hb_nonneg (fun _ => le_max_right _ _) hfm_int
  have hsub := boundedVariationOn_sub hfp_bv hfm_bv
  have hii_p : IntervalIntegrable fp volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).2 hfp_int
  have hii_m : IntervalIntegrable fm volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).2 hfm_int
  refine boundedVariationOn_congr hsub fun t ht => ?_
  have his_p : IntervalIntegrable fp volume 0 t := hii_p.mono_set (by
    rw [uIcc_of_le hT, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
  have his_m : IntervalIntegrable fm volume 0 t := hii_m.mono_set (by
    rw [uIcc_of_le hT, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
  rw [← intervalIntegral.integral_sub his_p his_m]
  congr 1
  funext r
  dsimp only [fp, fm]
  rcases le_total (f r) 0 with hr | hr <;> simp [hr]

private lemma integral_prim_mul_deriv {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T) volume)
    {η : ℝ → ℝ} (hη_cd : ContDiff ℝ 2 η) (_hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ioo 0 T) :
    -(∫ t in Ioo 0 T, (∫ r in (0 : ℝ)..t, f r) * deriv η t) = ∫ t in Ioo 0 T, f t * η t := by
  have hfi : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hf
  let P : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, f r
  have hPac : AbsolutelyContinuousOnInterval P 0 T :=
    hfi.absolutelyContinuousOnInterval_intervalIntegral (by simp [hT.le])
  have hηac : AbsolutelyContinuousOnInterval η 0 T :=
    ((hη_cd.of_le (by norm_num)).contDiffOn).absolutelyContinuousOnInterval
  have hη0 : η 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hη_sub h).1.false
  have hηT : η T = 0 := image_eq_zero_of_notMem_tsupport fun h => (hη_sub h).2.false
  have hparts := hPac.integral_mul_deriv_eq_deriv_mul hηac
  rw [hη0, hηT, mul_zero, mul_zero, sub_self, zero_sub] at hparts
  have hderiv : (∫ t in (0 : ℝ)..T, deriv P t * η t) = ∫ t in (0 : ℝ)..T, f t * η t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hfi.ae_hasDerivAt_integral] with t ht htab
    rw [(ht (uIoc_subset_uIcc htab) 0 (by simp [hT.le])).deriv]
  rw [hderiv] at hparts
  have hL : (∫ t in Ioo 0 T, P t * deriv η t) = ∫ t in (0 : ℝ)..T, P t * deriv η t := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  have hR : (∫ t in Ioo 0 T, f t * η t) = ∫ t in (0 : ℝ)..T, f t * η t := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  rw [hL, hR]
  linarith [hparts]

private lemma antitoneOn_of_nonneg_integral_mul_deriv {T : ℝ} (_hT : 0 < T) {G : ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 T))
    (hweak : ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      (∀ t, 0 ≤ η t) → 0 ≤ ∫ t in Ioo 0 T, G t * deriv η t) :
    AntitoneOn G (Icc 0 T) := by
  have h_open : AntitoneOn G (Ioo 0 T) := by
    intro a ha b hb hab
    rcases hab.eq_or_lt with rfl | hablt
    · exact le_rfl
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hδ2 : 0 < δ / 2 := by positivity
    have hGa : ContinuousAt G a := hG.continuousAt (Icc_mem_nhds ha.1 ha.2)
    have hGb : ContinuousAt G b := hG.continuousAt (Icc_mem_nhds hb.1 hb.2)
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.continuousAt_iff.mp hGa (δ / 2) hδ2
    obtain ⟨ε₂, hε₂_pos, hε₂⟩ := Metric.continuousAt_iff.mp hGb (δ / 2) hδ2
    let ε : ℝ := (min (min ε₁ ε₂) (min (min a (T - b)) ((b - a) / 2))) / 2
    have hε_pos : 0 < ε := by
      have ha_pos : 0 < a := ha.1
      have hTb_pos : 0 < T - b := sub_pos.mpr hb.2
      have hba_pos : 0 < (b - a) / 2 := by linarith
      dsimp only [ε]; positivity
    have hε_a : ε < a := by
      have : ε ≤ a / 2 := by
        calc ε ≤ (min (min a (T - b)) ((b - a) / 2)) / 2 :=
            div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
          _ ≤ (min a (T - b)) / 2 :=
            div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
          _ ≤ a / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      linarith [ha.1]
    have hε_Tb : ε < T - b := by
      have : ε ≤ (T - b) / 2 := by
        calc ε ≤ (min (min a (T - b)) ((b - a) / 2)) / 2 :=
            div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
          _ ≤ (min a (T - b)) / 2 :=
            div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
          _ ≤ (T - b) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      linarith [sub_pos.mpr hb.2]
    have hε_ba : 2 * ε < b - a := by
      have : 2 * ε ≤ (b - a) / 2 := by
        calc 2 * ε = min (min ε₁ ε₂) (min (min a (T - b)) ((b - a) / 2)) := by dsimp only [ε]; ring
          _ ≤ min (min a (T - b)) ((b - a) / 2) := min_le_right _ _
          _ ≤ (b - a) / 2 := min_le_right _ _
      linarith
    have hε₁_le : ε < ε₁ := by
      have : ε ≤ ε₁ / 2 := by
        calc ε ≤ (min ε₁ ε₂) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
          _ ≤ ε₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      linarith
    have hε₂_le : ε < ε₂ := by
      have : ε ≤ ε₂ / 2 := by
        calc ε ≤ (min ε₁ ε₂) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
          _ ≤ ε₂ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      linarith
    let χ₁ : ContDiffBump a := ⟨ε / 2, ε * 3 / 4, by linarith, by linarith⟩
    let χ₂ : ContDiffBump b := ⟨ε / 2, ε * 3 / 4, by linarith, by linarith⟩
    let ψ₁ : ℝ → ℝ := χ₁.normed volume
    let ψ₂ : ℝ → ℝ := χ₂.normed volume
    have hψ₁_cd : ContDiff ℝ ∞ ψ₁ := χ₁.contDiff_normed
    have hψ₂_cd : ContDiff ℝ ∞ ψ₂ := χ₂.contDiff_normed
    have hψ₁_int1 : (∫ r, ψ₁ r) = 1 := χ₁.integral_normed
    have hψ₂_int1 : (∫ r, ψ₂ r) = 1 := χ₂.integral_normed
    have hψ₁_intble : Integrable ψ₁ volume := χ₁.integrable_normed
    have hψ₂_intble : Integrable ψ₂ volume := χ₂.integrable_normed
    let u : ℝ → ℝ := fun t => ψ₁ t - ψ₂ t
    let η : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, u r
    have hψ₁_sub : ∀ r, r ∉ Ioo (a - ε) (a + ε) → ψ₁ r = 0 := fun r hr =>
      image_eq_zero_of_notMem_tsupport fun hmem => by
        rw [χ₁.tsupport_normed_eq] at hmem
        have hd : |r - a| ≤ ε * 3 / 4 := by
          simpa [Metric.mem_closedBall, Real.dist_eq, χ₁] using hmem
        exact hr ⟨by linarith [(abs_le.mp hd).1], by linarith [(abs_le.mp hd).2]⟩
    have hψ₂_sub : ∀ r, r ∉ Ioo (b - ε) (b + ε) → ψ₂ r = 0 := fun r hr =>
      image_eq_zero_of_notMem_tsupport fun hmem => by
        rw [χ₂.tsupport_normed_eq] at hmem
        have hd : |r - b| ≤ ε * 3 / 4 := by
          simpa [Metric.mem_closedBall, Real.dist_eq, χ₂] using hmem
        exact hr ⟨by linarith [(abs_le.mp hd).1], by linarith [(abs_le.mp hd).2]⟩
    have hu_cont : Continuous u := hψ₁_cd.continuous.sub hψ₂_cd.continuous
    have hu_cd : ContDiff ℝ ∞ u := hψ₁_cd.sub hψ₂_cd
    have hη_deriv : ∀ t, HasDerivAt η (u t) t := fun t =>
      (hu_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hη_cd : ContDiff ℝ 2 η := by
      have : ContDiff ℝ ∞ η := contDiff_infty_iff_deriv.mpr
        ⟨fun t => (hη_deriv t).differentiableAt, by
          rw [show deriv η = u from funext fun t => (hη_deriv t).deriv]; exact hu_cd⟩
      exact this.of_le (by simp)
    have hψ₁_int0 : ∀ t ≥ a + ε, (∫ r in (0 : ℝ)..t, ψ₁ r) = 1 := fun t ht => by
      have hsupp : Function.support ψ₁ ⊆ Ioc (0 : ℝ) t := fun r hr => by
        have hr_in : r ∈ Ioo (a - ε) (a + ε) := by
          by_contra hn; exact hr (hψ₁_sub r hn)
        exact ⟨by linarith [hr_in.1], hr_in.2.le.trans ht⟩
      rw [← hψ₁_int1]
      exact intervalIntegral.integral_eq_integral_of_support_subset hsupp
    have hψ₂_int0 : ∀ t ≥ b + ε, (∫ r in (0 : ℝ)..t, ψ₂ r) = 1 := fun t ht => by
      have hsupp : Function.support ψ₂ ⊆ Ioc (0 : ℝ) t := fun r hr => by
        have hr_in : r ∈ Ioo (b - ε) (b + ε) := by
          by_contra hn; exact hr (hψ₂_sub r hn)
        exact ⟨by linarith [hr_in.1], hr_in.2.le.trans ht⟩
      rw [← hψ₂_int1]
      exact intervalIntegral.integral_eq_integral_of_support_subset hsupp
    have hη_left : ∀ t ≤ a - ε, η t = 0 := fun t ht => by
      dsimp only [η]
      apply intervalIntegral.integral_zero_ae
      exact Eventually.of_forall fun r hr => by
        have hr_in := uIoc_subset_uIcc hr
        have hr_le : r ≤ a - ε := by
          rcases le_total 0 t with h0t | ht0
          · rw [uIcc_of_le h0t] at hr_in; exact hr_in.2.trans ht
          · rw [uIcc_of_ge ht0] at hr_in; exact hr_in.2.trans (by linarith)
        have h1 : ψ₁ r = 0 := hψ₁_sub r fun h => by linarith [h.1]
        have h2 : ψ₂ r = 0 := hψ₂_sub r fun h => by linarith [h.1]
        dsimp only [u]; rw [h1, h2, sub_zero]
    have hη_right : ∀ t ≥ b + ε, η t = 0 := fun t ht => by
      dsimp only [η, u]
      rw [intervalIntegral.integral_sub (hψ₁_cd.continuous.intervalIntegrable 0 t)
        (hψ₂_cd.continuous.intervalIntegrable 0 t),
        hψ₁_int0 t (by linarith), hψ₂_int0 t ht, sub_self]
    have hη_supp_sub : Function.support η ⊆ Icc (a - ε) (b + ε) := fun t ht => by
      by_contra hnot
      change ¬(a - ε ≤ t ∧ t ≤ b + ε) at hnot
      rcases not_and_or.mp hnot with h1 | h2
      · exact ht (hη_left t (le_of_not_ge h1))
      · exact ht (hη_right t (le_of_not_ge h2))
    have hη_csupp : HasCompactSupport η :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hη_supp_sub
    have hη_tsub : tsupport η ⊆ Ioo 0 T := fun t ht => by
      have ht' := closure_minimal hη_supp_sub isClosed_Icc ht
      exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    have hη_nn : ∀ t, 0 ≤ η t := fun t => by
      rcases le_total t (b - ε) with ht_le | ht_ge
      · rcases le_total t (a - ε) with h0 | h0
        · rw [hη_left t h0]
        · dsimp only [η]
          have h2zero : (∫ r in (0 : ℝ)..t, u r) = ∫ r in (0 : ℝ)..t, ψ₁ r := by
            apply intervalIntegral.integral_congr_ae
            exact Eventually.of_forall fun r hr => by
              rw [uIoc_of_le (by linarith)] at hr
              have h2 : ψ₂ r = 0 := hψ₂_sub r fun h => by linarith [h.1, hr.2]
              dsimp only [u]; rw [h2, sub_zero]
          rw [h2zero]
          exact intervalIntegral.integral_nonneg (by linarith) fun r _ => χ₁.nonneg_normed r
      · dsimp only [η, u]
        rw [intervalIntegral.integral_sub (hψ₁_cd.continuous.intervalIntegrable 0 t)
          (hψ₂_cd.continuous.intervalIntegrable 0 t),
          hψ₁_int0 t (by linarith)]
        have hle1 : (∫ r in (0 : ℝ)..t, ψ₂ r) ≤ 1 := by
          rw [intervalIntegral.integral_of_le (by linarith), ← hψ₂_int1]
          exact setIntegral_le_integral hψ₂_intble (Eventually.of_forall χ₂.nonneg_normed)
        linarith
    have hineq := hweak η hη_cd hη_csupp hη_tsub hη_nn
    have hderiv_eq : (fun t => G t * deriv η t) = fun t => G t * ψ₁ t - G t * ψ₂ t := funext fun t => by
      rw [(hη_deriv t).deriv]; dsimp only [u]; ring
    rw [hderiv_eq] at hineq
    have hint_aux : ∀ (c : ℝ) (hc0 : 0 < c - ε) (hcT : c + ε < T) (ψ : ℝ → ℝ)
        (hψ_sub : ∀ r, r ∉ Ioo (c - ε) (c + ε) → ψ r = 0)
        (hψ_cont : Continuous ψ),
        Integrable (fun t => G t * ψ t) volume ∧
        (∫ t in Ioo 0 T, G t * ψ t) = ∫ t, G t * ψ t := by
      intro c hc0 hcT ψ hψ_sub hψ_cont
      have h_on : IntegrableOn (fun t => G t * ψ t) (Icc (c - ε) (c + ε)) volume :=
        (hG.mono (Icc_subset_Icc hc0.le hcT.le) |>.mul hψ_cont.continuousOn).integrableOn_Icc
      have h_ind : (Icc (c - ε) (c + ε)).indicator (fun t => G t * ψ t) = fun t => G t * ψ t := by
        funext t
        by_cases ht : t ∈ Icc (c - ε) (c + ε)
        · simp [ht]
        · have ht' : t ∉ Ioo (c - ε) (c + ε) := fun h => ht (Ioo_subset_Icc_self h)
          simp [ht, hψ_sub t ht']
      have hint : Integrable (fun t => G t * ψ t) volume := by
        have h1 := (integrable_indicator_iff measurableSet_Icc).mpr h_on
        rwa [h_ind] at h1
      have heq : (∫ t in Ioo 0 T, G t * ψ t) = ∫ t, G t * ψ t := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
        have ht' : t ∉ Ioo (c - ε) (c + ε) := fun h => ht ⟨hc0.trans h.1, h.2.trans hcT⟩
        rw [hψ_sub t ht', mul_zero]
      exact ⟨hint, heq⟩
    obtain ⟨hint1, heq1⟩ := hint_aux a (by linarith) (by linarith) ψ₁ hψ₁_sub hψ₁_cd.continuous
    obtain ⟨hint2, heq2⟩ := hint_aux b (by linarith) (by linarith) ψ₂ hψ₂_sub hψ₂_cd.continuous
    rw [integral_sub hint1.integrableOn hint2.integrableOn, heq1, heq2] at hineq
    have hbd1 : (∫ t, G t * ψ₁ t) ≤ G a + δ / 2 := by
      have hsub : (∫ t, G t * ψ₁ t) - G a = ∫ t, (G t - G a) * ψ₁ t := by
        have ha_int : Integrable (fun t => G a * ψ₁ t) volume := hψ₁_intble.const_mul _
        conv_lhs => rw [show G a = ∫ t, G a * ψ₁ t by rw [integral_const_mul, hψ₁_int1, mul_one]]
        rw [← integral_sub hint1 ha_int]
        congr 1; funext t; ring
      have hle : (∫ t, (G t - G a) * ψ₁ t) ≤ ∫ t, (δ / 2) * ψ₁ t := by
        refine integral_mono ((hint1.sub (hψ₁_intble.const_mul _)).congr (Eventually.of_forall fun t => by
          dsimp only [Pi.sub_apply]; ring))
          (hψ₁_intble.const_mul _) fun t => ?_
        by_cases ht : t ∈ Ioo (a - ε) (a + ε)
        · have hdist : dist t a < ε₁ := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [ht.1, hε₁_le], by linarith [ht.2, hε₁_le]⟩
          have hGdiff := (abs_lt.mp (by simpa [Real.dist_eq] using hε₁ hdist)).2
          exact mul_le_mul_of_nonneg_right hGdiff.le (χ₁.nonneg_normed t)
        · rw [hψ₁_sub t ht, mul_zero, mul_zero]
      rw [integral_const_mul, hψ₁_int1, mul_one] at hle
      linarith
    have hbd2 : G b - δ / 2 ≤ ∫ t, G t * ψ₂ t := by
      have hsub : G b - (∫ t, G t * ψ₂ t) = ∫ t, (G b - G t) * ψ₂ t := by
        have hb_int : Integrable (fun t => G b * ψ₂ t) volume := hψ₂_intble.const_mul _
        conv_lhs => rw [show G b = ∫ t, G b * ψ₂ t by rw [integral_const_mul, hψ₂_int1, mul_one]]
        rw [← integral_sub hb_int hint2]
        congr 1; funext t; ring
      have hle : (∫ t, (G b - G t) * ψ₂ t) ≤ ∫ t, (δ / 2) * ψ₂ t := by
        refine integral_mono (((hψ₂_intble.const_mul _).sub hint2).congr (Eventually.of_forall fun t => by
          dsimp only [Pi.sub_apply]; ring))
          (hψ₂_intble.const_mul _) fun t => ?_
        by_cases ht : t ∈ Ioo (b - ε) (b + ε)
        · have hdist : dist t b < ε₂ := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [ht.1, hε₂_le], by linarith [ht.2, hε₂_le]⟩
          have hGdiff := (abs_lt.mp (by simpa [Real.dist_eq] using hε₂ hdist)).1
          exact mul_le_mul_of_nonneg_right (by linarith) (χ₂.nonneg_normed t)
        · rw [hψ₂_sub t ht, mul_zero, mul_zero]
      rw [integral_const_mul, hψ₂_int1, mul_one] at hle
      linarith
    linarith
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hablt
  · exact le_rfl
  let m : ℝ := (a + b) / 2
  have hm_lt : a < m := by dsimp only [m]; linarith
  have hlt_m : m < b := by dsimp only [m]; linarith
  let an : ℕ → ℝ := fun n => a + (m - a) / ((n : ℝ) + 2)
  let bn : ℕ → ℝ := fun n => b - (b - m) / ((n : ℝ) + 2)
  have han_mem : ∀ n : ℕ, an n ∈ Ioo 0 T := fun n => by
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hstep1 : 0 < (m - a) / ((n : ℝ) + 2) := div_pos (by linarith) hden
    have hstep2 : (m - a) / ((n : ℝ) + 2) < m - a := by
      rw [div_lt_iff₀ hden]
      have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    exact ⟨by linarith [ha.1], by linarith [hb.2]⟩
  have hbn_mem : ∀ n : ℕ, bn n ∈ Ioo 0 T := fun n => by
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hstep1 : 0 < (b - m) / ((n : ℝ) + 2) := div_pos (by linarith) hden
    have hstep2 : (b - m) / ((n : ℝ) + 2) < b - m := by
      rw [div_lt_iff₀ hden]
      have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    exact ⟨by linarith [ha.1], by linarith [hb.2]⟩
  have han_le_bn : ∀ n : ℕ, an n ≤ bn n := fun n => by
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : (m - a) / ((n : ℝ) + 2) < m - a := by
      rw [div_lt_iff₀ hden]
      have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    have h2 : (b - m) / ((n : ℝ) + 2) < b - m := by
      rw [div_lt_iff₀ hden]
      have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    dsimp only [an, bn]; linarith
  have han_tend : Tendsto an atTop (𝓝[Icc 0 T] a) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => Ioo_subset_Icc_self (han_mem n)⟩
    have h0 : Tendsto (fun n : ℕ => (m - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [an] using tendsto_const_nhds.add h0
  have hbn_tend : Tendsto bn atTop (𝓝[Icc 0 T] b) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => Ioo_subset_Icc_self (hbn_mem n)⟩
    have h0 : Tendsto (fun n : ℕ => (b - m) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [bn] using tendsto_const_nhds.sub h0
  exact le_of_tendsto_of_tendsto ((hG b hb).tendsto.comp hbn_tend) ((hG a ha).tendsto.comp han_tend)
    (Eventually.of_forall fun n => h_open (han_mem n) (hbn_mem n) (han_le_bn n))

private lemma boundedVariationOn_of_distributional_deriv_le {T : ℝ} (hT : 0 ≤ T) {C f : ℝ → ℝ}
    (hC : ContinuousOn C (Icc 0 T)) (hf : IntegrableOn f (Ioo 0 T) volume)
    (hineq : ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      (∀ t, 0 ≤ η t) → -(∫ t in Ioo 0 T, C t * deriv η t) ≤ ∫ t in Ioo 0 T, f t * η t) :
    BoundedVariationOn C (Icc 0 T) := by
  rcases hT.eq_or_lt with rfl | hTpos
  · rw [Icc_self]
    exact BoundedVariationOn.of_subsingleton Set.subsingleton_singleton
  let P : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, f r
  let G : ℝ → ℝ := fun t => C t - P t
  have hfi : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hTpos.le).2 hf
  have hPac : AbsolutelyContinuousOnInterval P 0 T :=
    hfi.absolutelyContinuousOnInterval_intervalIntegral (by simp [hTpos.le])
  have hPcont : ContinuousOn P (Icc 0 T) := by
    simpa only [uIcc_of_le hTpos.le] using hPac.continuousOn
  have hGcont : ContinuousOn G (Icc 0 T) := hC.sub hPcont
  have hG_antitone : AntitoneOn G (Icc 0 T) := by
    refine antitoneOn_of_nonneg_integral_mul_deriv hTpos hGcont fun η hη_cd hη_supp hη_sub hη_nn => ?_
    have hC_int : IntegrableOn (fun t => C t * deriv η t) (Ioo 0 T) volume :=
      (hC.mul ((hη_cd.continuous_deriv (by norm_num)).continuousOn)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hP_int : IntegrableOn (fun t => P t * deriv η t) (Ioo 0 T) volume :=
      (hPcont.mul ((hη_cd.continuous_deriv (by norm_num)).continuousOn)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hrew : (fun t => G t * deriv η t) = fun t => C t * deriv η t - P t * deriv η t := funext fun t => by
      dsimp only [G]; ring
    rw [hrew, integral_sub hC_int hP_int]
    have hp := integral_prim_mul_deriv hTpos hf hη_cd hη_supp hη_sub
    have hcp := hineq η hη_cd hη_supp hη_sub hη_nn
    linarith [hp, hcp]
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hGcont.abs
  have hG_bv : BoundedVariationOn G (Icc 0 T) :=
    antitoneOn_boundedVariationOn (C := max M 0) hG_antitone fun t ht => (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  have hP_bv : BoundedVariationOn P (Icc 0 T) := boundedVariationOn_intervalIntegral hTpos.le hf
  have h_add := boundedVariationOn_add hG_bv hP_bv
  refine boundedVariationOn_congr h_add fun t _ => ?_
  dsimp only [G]; ring

end DistributionalBV

section WeakComparisonHelpers

private lemma map_toLp_withDensity_eq_wc {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (hg : Measurable g) :
    Measure.map (WithLp.toLp 2) (volume.withDensity fun z => ENNReal.ofReal (g z)) =
      volume.withDensity fun w => ENNReal.ofReal (g w.ofLp) := by
  let V := EuclideanSpace ℝ (Fin d)
  let P := V × V
  let P2 := WithLp 2 P
  have heLp : Continuous (WithLp.toLp 2 : P → P2) := (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous
  have hofLp : Continuous (WithLp.ofLp : P2 → P) := (WithLp.prodContinuousLinearEquiv 2 ℝ V V).continuous
  have hvol : (Measure.map (WithLp.toLp 2 : P → P2) volume : Measure P2) = volume :=
    (WithLp.volume_preserving_toLp V V).map_eq
  rw [← hvol]
  refine Measure.ext fun s hs => ?_
  have hm_f : Measurable (s.indicator (fun w : P2 => ENNReal.ofReal (g (WithLp.ofLp w)))) :=
    (ENNReal.measurable_ofReal.comp (hg.comp hofLp.measurable)).indicator hs
  rw [Measure.map_apply heLp.measurable hs, withDensity_apply _ (hs.preimage heLp.measurable),
    withDensity_apply _ hs, ← lintegral_indicator (hs.preimage heLp.measurable),
    ← lintegral_indicator hs, lintegral_map hm_f heLp.measurable]
  refine lintegral_congr fun z => ?_
  by_cases hz : WithLp.toLp 2 z ∈ s <;> simp [hz]

private lemma gibbs_prod_eq_withDensity {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume) :
    let V := EuclideanSpace ℝ (Fin d)
    let w : V × V → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) *
        (((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹ * Real.exp (-(‖z.2‖ ^ 2) / 2))
    (gibbsMeasure volume U hZ).prod (stdGaussian V) =
      volume.withDensity (fun z => ENNReal.ofReal (w z)) := by
  intro V w
  rw [gibbsMeasure, stdGaussian_eq_withDensity]
  have hm1 : Measurable (fun x : V => ENNReal.ofReal (Real.exp (-U x) / ∫ y, Real.exp (-U y))) :=
    (((Real.continuous_exp.comp hU.continuous.neg).div_const _).measurable).ennreal_ofReal
  have hm2 : Measurable (fun v : V => ENNReal.ofReal (stdGaussianPDFReal v)) :=
    measurable_stdGaussianPDFReal.ennreal_ofReal
  rw [prod_withDensity₀ hm1.aemeasurable hm2.aemeasurable, ← Measure.volume_eq_prod]
  refine withDensity_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [Pi.mul_apply, w, stdGaussianPDFReal]
  have h1 : 0 ≤ Real.exp (-U z.1) / ∫ y, Real.exp (-U y) :=
    div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
  exact (ENNReal.ofReal_mul h1).symm

private lemma gibbs_prod_density_pos {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    0 < (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) *
      (((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹ * Real.exp (-(‖z.2‖ ^ 2) / 2)) := by
  have hZp := gibbs_partition_pos hZ
  positivity

private lemma memLp_two_of_finite_action_density {d : ℕ}
    {T : ℝ}
    {ρ : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {F : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ_m : Measurable ρ) (hF_m : Measurable F)
    (hρ_nn : ∀ p, 0 ≤ ρ p) (h_vac : ∀ p, ρ p = 0 → F p = 0)
    (haction : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
      (‖F p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ p)) < ⊤) :
    let P := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
    let P2 := WithLp 2 P
    MemLp (fun q : ℝ × P2 => (Real.sqrt (ρ (q.1, q.2.ofLp)))⁻¹ • F (q.1, q.2.ofLp)) 2
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  intro P P2
  let hm_ofLp : Continuous (WithLp.ofLp : P2 → P) := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous
  let G : ℝ × P → EuclideanSpace ℝ (Fin d) := fun p => (Real.sqrt (ρ p))⁻¹ • F p
  have hG_m : Measurable G :=
    ((Real.continuous_sqrt.measurable.comp hρ_m).inv).smul hF_m
  have hG_m2 : Measurable (fun q : ℝ × P2 => G (q.1, q.2.ofLp)) :=
    hG_m.comp (measurable_fst.prodMk (hm_ofLp.measurable.comp measurable_snd))
  have h_eLp_lt : eLpNorm (fun q : ℝ × P2 => G (q.1, q.2.ofLp)) 2
      ((volume.restrict (Ioo 0 T)).prod volume) < ⊤ := by
    have hmp : MeasurePreserving (fun q : ℝ × P2 => (q.1, q.2.ofLp))
        ((volume.restrict (Ioo 0 T)).prod volume) ((volume.restrict (Ioo 0 T)).prod volume) :=
      (MeasurePreserving.id _).prod (WithLp.volume_preserving_ofLp _ _)
    have h_eq : eLpNorm (fun q : ℝ × P2 => G (q.1, q.2.ofLp)) 2
        ((volume.restrict (Ioo 0 T)).prod volume) =
        eLpNorm G 2 ((volume.restrict (Ioo 0 T)).prod volume) :=
      eLpNorm_comp_measurePreserving hG_m.aestronglyMeasurable hmp
    rw [h_eq]
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)]
    · rw [Measure.restrict_prod_eq_prod_univ]
      refine lt_of_le_of_lt (lintegral_mono fun p => ?_) haction
      rw [ENNReal.toReal_ofNat, ENNReal.rpow_two]
      by_cases hρ0 : ρ p = 0
      · have hF0 : F p = 0 := h_vac p hρ0
        simp [G, hρ0, hF0]
      · have hρp : 0 < ρ p := lt_of_le_of_ne (hρ_nn p) (Ne.symm hρ0)
        have hsq : Real.sqrt (ρ p) ≠ 0 := (Real.sqrt_pos.mpr hρp).ne'
        dsimp only [G]
        rw [eNorm_smul, mul_pow]
        have h_en : ‖(Real.sqrt (ρ p))⁻¹‖ₑ ^ 2 = (ENNReal.ofReal (ρ p))⁻¹ := by
          rw [← ofReal_norm, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
            ← ENNReal.ofReal_pow (inv_nonneg.mpr (Real.sqrt_nonneg _)),
            inv_pow, Real.sq_sqrt (hρ_nn p), ENNReal.ofReal_inv_of_pos hρp]
        rw [h_en, div_eq_mul_inv, mul_comm]
        rfl
    · exact hG_m.aestronglyMeasurable
  exact h_eLp_lt

private lemma w2_continuous_of_compact_smooth_density {d : ℕ} {T : ℝ} (_hT : 0 ≤ T)
    {ρ : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ p, 0 ≤ ρ p) {R : ℝ}
    (hsupp : ∀ p, p.2 ∉ closedBall (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) R → ρ p = 0)
    (ν : C(Icc 0 T, ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    (hν : ∀ t : Icc 0 T, (ν t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
      volume.withDensity (fun z => ENNReal.ofReal (ρ (t.1, z)))) :
    let P := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
    let P2 := WithLp 2 P
    let ν_lp : Icc 0 T → ProbabilityMeasure P2 := fun t => (ν t).map (WithLp.toLp 2)
    ∀ t : Icc 0 T, Tendsto (fun s => wasserstein 2 (ν_lp s) (ν_lp t)) (𝓝 t) (𝓝 0) := by
  intro P P2 ν_lp t
  let R₀ : ℝ := max R 0
  have hρ_m : ∀ s : Icc 0 T, Measurable (fun w : P2 => ρ (s.1, w.ofLp)) := fun s =>
    (hρ_cd.continuous.comp (continuous_const.prodMk (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous)).measurable
  have hν_lp : ∀ s : Icc 0 T, (ν_lp s : Measure P2) = volume.withDensity (fun w => ENNReal.ofReal (ρ (s.1, w.ofLp))) := by
    intro s
    have hm_toLp : Continuous (WithLp.toLp 2 : P → P2) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous
    rw [ProbabilityMeasure.toMeasure_map, hν s]
    exact map_toLp_withDensity_eq_wc (fun z => ρ (s.1, z))
      (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hcomp_Z : IsCompact (Icc 0 T ×ˢ closedBall (0 : P) R₀) := isCompact_Icc.prod (isCompact_closedBall 0 R₀)
  obtain ⟨M_ρ, hM_ρ⟩ := hcomp_Z.bddAbove_image hρ_cd.continuous.continuousOn
  have hbd_sq : ∀ (s : Icc 0 T),
      wasserstein 2 (ν_lp s) (ν_lp t) ^ (2 : ℝ) ≤
        2 * ∫⁻ w : P2, ‖w‖ₑ ^ (2 : ℝ) * ENNReal.ofReal |ρ (s.1, w.ofLp) - ρ (t.1, w.ofLp)| := fun s =>
    wasserstein_two_sq_le_two_lintegral_norm_sq_sub volume (ν_lp s) (ν_lp t)
      (hρ_m s) (hρ_m t)
      (Eventually.of_forall fun _ => hρ_nn _) (Eventually.of_forall fun _ => hρ_nn _)
      (hν_lp s) (hν_lp t)
  have h_real_lim : Tendsto (fun s : Icc 0 T =>
      ∫ w : P2, ‖w‖ ^ 2 * |ρ (s.1, w.ofLp) - ρ (t.1, w.ofLp)|) (𝓝 t) (𝓝 0) := by
    let B₀ := max M_ρ 0
    let dom : P2 → ℝ := ((WithLp.ofLp : P2 → P) ⁻¹' closedBall (0 : P) R₀).indicator fun _ => 2 * R₀ ^ 2 * (2 * B₀)
    have hS_meas : MeasurableSet ((WithLp.ofLp : P2 → P) ⁻¹' closedBall (0 : P) R₀) :=
      measurableSet_closedBall.preimage (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.measurable
    have hS_fin : (volume : Measure P2) ((WithLp.ofLp : P2 → P) ⁻¹' closedBall (0 : P) R₀) < ⊤ := by
      rw [(WithLp.volume_preserving_ofLp _ _).measure_preimage measurableSet_closedBall.nullMeasurableSet]
      exact measure_closedBall_lt_top
    have hdom_int : Integrable dom volume :=
      (integrable_indicator_iff hS_meas).mpr (integrableOn_const (C := 2 * R₀ ^ 2 * (2 * B₀)) hS_fin.ne)
    let hm_ofLp : Continuous (WithLp.ofLp : P2 → P) := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous
    have h_tend := tendsto_integral_filter_of_dominated_convergence
      (F := fun (s : Icc 0 T) (w : P2) => ‖w‖ ^ 2 * |ρ (s.1, w.ofLp) - ρ (t.1, w.ofLp)|)
      (f := fun _ : P2 => (0 : ℝ)) dom
      (Eventually.of_forall fun (s : Icc 0 T) => by
        have hcont_s : Continuous (fun w : P2 => ‖w‖ ^ 2 * |ρ (s.1, w.ofLp) - ρ (t.1, w.ofLp)|) :=
          (continuous_norm.pow 2).mul (((hρ_cd.continuous.comp (continuous_const.prodMk hm_ofLp)).sub
            (hρ_cd.continuous.comp (continuous_const.prodMk hm_ofLp))).abs)
        exact hcont_s.aestronglyMeasurable)
      (Eventually.of_forall fun (s : Icc 0 T) => Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
        by_cases hw : w.ofLp ∈ closedBall (0 : P) R₀
        · have hw' : w ∈ ((WithLp.ofLp : P2 → P) ⁻¹' closedBall (0 : P) R₀) := hw
          dsimp only [dom]
          rw [Set.indicator_of_mem hw']
          have hnorm_w : ‖w‖ ^ 2 ≤ 2 * R₀ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2 w]
            have h1 : ‖w.fst‖ ≤ R₀ := (norm_fst_le w.ofLp).trans (mem_closedBall_zero_iff.mp hw)
            have h2 : ‖w.snd‖ ≤ R₀ := (norm_snd_le w.ofLp).trans (mem_closedBall_zero_iff.mp hw)
            calc ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2
                ≤ R₀ ^ 2 + R₀ ^ 2 := add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)
              _ = 2 * R₀ ^ 2 := by ring
          have hdiff_ρ : |ρ (s.1, w.ofLp) - ρ (t.1, w.ofLp)| ≤ 2 * B₀ := by
            have hs_b : ρ (s.1, w.ofLp) ≤ B₀ := (hM_ρ ⟨(s.1, w.ofLp), ⟨s.2, hw⟩, rfl⟩).trans (le_max_left _ _)
            have ht_b : ρ (t.1, w.ofLp) ≤ B₀ := (hM_ρ ⟨(t.1, w.ofLp), ⟨t.2, hw⟩, rfl⟩).trans (le_max_left _ _)
            rw [abs_le]
            exact ⟨by linarith [hρ_nn (s.1, w.ofLp), hρ_nn (t.1, w.ofLp), le_max_right M_ρ 0],
              by linarith [hρ_nn (s.1, w.ofLp), hρ_nn (t.1, w.ofLp), le_max_right M_ρ 0]⟩
          exact mul_le_mul hnorm_w hdiff_ρ (abs_nonneg _) (by positivity)
        · have hw' : w ∉ ((WithLp.ofLp : P2 → P) ⁻¹' closedBall (0 : P) R₀) := hw
          have hwR : w.ofLp ∉ closedBall (0 : P) R := fun h => hw (closedBall_subset_closedBall (le_max_left _ _) h)
          dsimp only [dom]
          change ‖w‖ ^ 2 * |ρ (s.1, w.ofLp) - ρ (t.1, w.ofLp)| ≤ _
          rw [Set.indicator_of_notMem hw', hsupp (s.1, w.ofLp) hwR, hsupp (t.1, w.ofLp) hwR,
            sub_self, abs_zero, mul_zero])
      hdom_int
      (Eventually.of_forall fun w => by
        have hc : Continuous fun s : Icc 0 T => ‖w‖ ^ 2 * |ρ (s.1, w.ofLp) - ρ (t.1, w.ofLp)| :=
          continuous_const.mul ((hρ_cd.continuous.comp (continuous_subtype_val.prodMk continuous_const)).sub
            continuous_const).abs
        simpa [sub_self] using (hc.continuousAt (x := t)).tendsto)
    rwa [integral_zero] at h_tend
  have h_enn_lim : Tendsto (fun s : Icc 0 T =>
      2 * ∫⁻ w : P2, ‖w‖ₑ ^ (2 : ℝ) * ENNReal.ofReal |ρ (s.1, w.ofLp) - ρ (t.1, w.ofLp)|) (𝓝 t) (𝓝 0) := by
    have heq : ∀ s : Icc 0 T,
        (∫⁻ w : P2, ‖w‖ₑ ^ (2 : ℝ) * ENNReal.ofReal |ρ (s.1, w.ofLp) - ρ (t.1, w.ofLp)|) =
          ENNReal.ofReal (∫ w : P2, ‖w‖ ^ 2 * |ρ (s.1, w.ofLp) - ρ (t.1, w.ofLp)|) := fun s => by
      have hint : Integrable (fun w : P2 => ‖w‖ ^ 2 * |ρ (s.1, w.ofLp) - ρ (t.1, w.ofLp)|) volume := by
        let B₀ := max M_ρ 0
        let dom : P2 → ℝ := ((WithLp.ofLp : P2 → P) ⁻¹' closedBall (0 : P) R₀).indicator fun _ => 2 * R₀ ^ 2 * (2 * B₀)
        have hS_meas : MeasurableSet ((WithLp.ofLp : P2 → P) ⁻¹' closedBall (0 : P) R₀) :=
          measurableSet_closedBall.preimage (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.measurable
        have hS_fin : (volume : Measure P2) ((WithLp.ofLp : P2 → P) ⁻¹' closedBall (0 : P) R₀) < ⊤ := by
          rw [(WithLp.volume_preserving_ofLp _ _).measure_preimage measurableSet_closedBall.nullMeasurableSet]
          exact measure_closedBall_lt_top
        refine ((integrable_indicator_iff hS_meas).mpr (integrableOn_const (C := 2 * R₀ ^ 2 * (2 * B₀)) hS_fin.ne)).mono'
          (((continuous_norm.pow 2).mul ((hρ_cd.continuous.comp (continuous_const.prodMk
            (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous)).sub
            (hρ_cd.continuous.comp (continuous_const.prodMk
              (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous))).abs).aestronglyMeasurable)
          (Eventually.of_forall fun w => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
            by_cases hw : w.ofLp ∈ closedBall (0 : P) R₀
            · rw [Set.indicator_of_mem (show w ∈ _ from hw)]
              have hnorm_w : ‖w‖ ^ 2 ≤ 2 * R₀ ^ 2 := by
                rw [WithLp.prod_norm_sq_eq_of_L2 w]
                have h1 : ‖w.fst‖ ≤ R₀ := (norm_fst_le w.ofLp).trans (mem_closedBall_zero_iff.mp hw)
                have h2 : ‖w.snd‖ ≤ R₀ := (norm_snd_le w.ofLp).trans (mem_closedBall_zero_iff.mp hw)
                calc ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2
                    ≤ R₀ ^ 2 + R₀ ^ 2 := add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)
                  _ = 2 * R₀ ^ 2 := by ring
              have hdiff_ρ : |ρ (s.1, w.ofLp) - ρ (t.1, w.ofLp)| ≤ 2 * B₀ := by
                have hs_b : ρ (s.1, w.ofLp) ≤ B₀ := (hM_ρ ⟨(s.1, w.ofLp), ⟨s.2, hw⟩, rfl⟩).trans (le_max_left M_ρ 0)
                have ht_b : ρ (t.1, w.ofLp) ≤ B₀ := (hM_ρ ⟨(t.1, w.ofLp), ⟨t.2, hw⟩, rfl⟩).trans (le_max_left M_ρ 0)
                rw [abs_le]
                exact ⟨by linarith [hρ_nn (s.1, w.ofLp), hρ_nn (t.1, w.ofLp), le_max_right M_ρ 0],
                  by linarith [hρ_nn (s.1, w.ofLp), hρ_nn (t.1, w.ofLp), le_max_right M_ρ 0]⟩
              exact mul_le_mul hnorm_w hdiff_ρ (abs_nonneg _) (by positivity)
            · have hwR : w.ofLp ∉ closedBall (0 : P) R := fun h => hw (closedBall_subset_closedBall (le_max_left _ _) h)
              rw [Set.indicator_of_notMem (show w ∉ _ from hw), hsupp (s.1, w.ofLp) hwR,
                hsupp (t.1, w.ofLp) hwR, sub_self, abs_zero, mul_zero])
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))]
      refine lintegral_congr fun w => ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [heq]
    have h0 : Tendsto (fun s : Icc 0 T => ENNReal.ofReal (∫ w : P2, ‖w‖ ^ 2 * |ρ (s.1, w.ofLp) - ρ (t.1, w.ofLp)|))
        (𝓝 t) (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp h_real_lim
    simpa [mul_zero] using ENNReal.Tendsto.const_mul h0 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  have hsq_lim : Tendsto (fun s : Icc 0 T => wasserstein 2 (ν_lp s) (ν_lp t) ^ (2 : ℝ)) (𝓝 t) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_enn_lim (fun _ => bot_le) hbd_sq
  have h_eq_pow : ∀ s : Icc 0 T,
      wasserstein 2 (ν_lp s) (ν_lp t) = (wasserstein 2 (ν_lp s) (ν_lp t) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := fun s => by
    rw [← ENNReal.rpow_mul]; norm_num
  rw [show (fun s : Icc 0 T => wasserstein 2 (ν_lp s) (ν_lp t)) =
      fun s => (wasserstein 2 (ν_lp s) (ν_lp t) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) from funext h_eq_pow]
  simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2)] using
    ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hsq_lim

private lemma bddAbove_of_tendsto_zero_wc {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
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

private lemma integral_norm_mul_le_sqrt_mul_sqrt_wc {α : Type*} [MeasurableSpace α]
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

private lemma sqrt_integral_norm_sq_le_add_wc {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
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
    integral_norm_mul_le_sqrt_mul_sqrt_wc (hf.sub hg) hg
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

private lemma integrable_inner_memLp_two_wc {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫) μ := by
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

private lemma spatial_marginal_ac_of_density {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (_hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (hν : (ν : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
      (gibbsMeasure volume U hZ |>.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).withDensity
        (fun z => ENNReal.ofReal (g z))) :
    ((ν.map Prod.fst : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) ≪ volume := by
  let V := EuclideanSpace ℝ (Fin d)
  let P := V × V
  let P2 := WithLp 2 P
  have hμ_ac : (gibbsMeasure volume U hZ |>.prod (stdGaussian V) : Measure P) ≪ volume := by
    rw [Measure.volume_eq_prod]
    exact (gibbsMeasure_absolutelyContinuous hZ).prod
      (by rw [stdGaussian_eq_withDensity]; exact withDensity_absolutelyContinuous _ _)
  have hν_ac : (ν : Measure P) ≪ volume := by
    rw [hν]; exact (withDensity_absolutelyContinuous _ _).trans hμ_ac
  let hm_toLp : Continuous (WithLp.toLp 2 : P → P2) := (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous
  have hν_lp_ac : ((ν.map (WithLp.toLp 2) : ProbabilityMeasure P2) : Measure P2) ≪ volume := by
    rw [ProbabilityMeasure.toMeasure_map,
      ← (WithLp.volume_preserving_toLp V V).map_eq]
    exact hν_ac.map hm_toLp.measurable
  have hsp := spatial_marginal_absolutelyContinuous_of_phase (ν.map (WithLp.toLp 2)) hν_lp_ac
  have hrew : ((ν.map (WithLp.toLp 2)).map (fun z : P2 => z.fst) : Measure V) =
      ((ν.map Prod.fst : ProbabilityMeasure V) : Measure V) := by
    rw [ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,
      Measure.map_map (WithLp.continuous_fst 2 V V).measurable hm_toLp.measurable]
    rfl
  rwa [hrew] at hsp

private lemma ctrl_limit_of_recovery {d : ℕ} {T : ℝ} (hT : 0 < T)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hσ2 : (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure (EuclideanSpace ℝ (Fin d)))) < ⊤)
    (ν : C(Icc 0 T, ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    (g : Icc 0 T → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (hg0 : ∀ s, ∀ᵐ z ∂(gibbsMeasure volume U hZ |>.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))), 0 ≤ g s z)
    (hmass : ∀ s, (∫ z, g s z ∂(gibbsMeasure volume U hZ |>.prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) = 1)
    (hν : ∀ s, (ν s : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
      (gibbsMeasure volume U hZ |>.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).withDensity
        (fun z => ENNReal.ofReal (g s z)))
    (W : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hW : Measurable W)
    (hcontrol : (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc 0 T hT.le t) z)
      ∂(gibbsMeasure volume U hZ |>.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) ∂volume.restrict (Ioo 0 T)) < ⊤)
    (ν_k : ℕ → C(Icc 0 T, ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    (ρ_k : ℕ → ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (F_k : ℕ → ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (R_bnd : ℕ → ℝ)
    (hk_ρcd : ∀ k, ContDiff ℝ ∞ (ρ_k k)) (hk_Fcd : ∀ k, ContDiff ℝ ∞ (F_k k))
    (hk_ρ0 : ∀ k p, 0 ≤ ρ_k k p) (hk_vac : ∀ k p, ρ_k k p = 0 → F_k k p = 0)
    (hk_supp : ∀ k p, p.2 ∉ closedBall (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (R_bnd k) →
      ρ_k k p = 0 ∧ F_k k p = 0)
    (hk_ν : ∀ k (t : Icc 0 T), (ν_k k t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
      volume.withDensity fun z => ENNReal.ofReal (ρ_k k (t.1, z)))
    (hk_act : ∀ k, (∫⁻ p in Ioo 0 T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
      (‖F_k k p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_k k p)) < ⊤)
    (hk_w2_sup : Tendsto (fun k => ⨆ t : Icc 0 T,
      wasserstein 2 ((ν_k k t).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2))) atTop (𝓝 0))
    (hk_wtL1 : Tendsto (fun k => ∫ p in Ioo 0 T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
      (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_k k p -
        (((Real.exp (-U p.2.1) / (∫ x, Real.exp (-U x))) *
          (((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹ * Real.exp (-(‖p.2.2‖ ^ 2) / 2))) *
          ((probabilityCurveKernel hT.le ν).rnDeriv (Kernel.const ℝ (gibbsMeasure volume U hZ |>.prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) p.1 p.2).toReal)|)
      atTop (𝓝 0))
    (hk_eLp : Tendsto (fun k => eLpNorm
      (fun p => (Real.sqrt (ρ_k k p))⁻¹ • F_k k p -
        (Real.sqrt (((Real.exp (-U p.2.1) / (∫ x, Real.exp (-U x))) *
          (((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹ * Real.exp (-(‖p.2.2‖ ^ 2) / 2))) *
          ((probabilityCurveKernel hT.le ν).rnDeriv (Kernel.const ℝ (gibbsMeasure volume U hZ |>.prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) p.1 p.2).toReal))⁻¹ •
          (((Real.exp (-U p.2.1) / (∫ x, Real.exp (-U x))) *
            (((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹ * Real.exp (-(‖p.2.2‖ ^ 2) / 2))) • W p))
      2 ((volume.restrict (Ioo 0 T)).prod volume)) atTop (𝓝 0))
    (hν_w2c : ∀ t : Icc 0 T, Tendsto (fun s => wasserstein 2 ((ν s).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2))) (𝓝 t) (𝓝 0))
    (hν2 : ∀ t : Icc 0 T, (∫⁻ z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      ‖z‖ₑ ^ (2 : ℝ) ∂((ν t).map (WithLp.toLp 2) : Measure (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))) < ⊤)
    (T_opt_k : ℕ → Icc 0 T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hTk_meas : ∀ k (t : Icc 0 T), Measurable (T_opt_k k t))
    (hTk_push : ∀ k (t : Icc 0 T), ((ν_k k t).map Prod.fst : Measure (EuclideanSpace ℝ (Fin d))).map (T_opt_k k t) =
      (σ : Measure (EuclideanSpace ℝ (Fin d))))
    (hTk_opt : ∀ k (t : Icc 0 T),
      (∫⁻ x, edist x (T_opt_k k t x) ^ (2 : ℝ) ∂((ν_k k t).map Prod.fst : Measure (EuclideanSpace ℝ (Fin d)))) =
        transportCost 2 ((ν_k k t).map Prod.fst) σ)
    (T_opt : Icc 0 T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hT_meas : ∀ t : Icc 0 T, Measurable (T_opt t))
    (hT_push : ∀ t : Icc 0 T, ((ν t).map Prod.fst : Measure (EuclideanSpace ℝ (Fin d))).map (T_opt t) =
      (σ : Measure (EuclideanSpace ℝ (Fin d))))
    (hT_opt : ∀ t : Icc 0 T,
      (∫⁻ x, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure (EuclideanSpace ℝ (Fin d)))) =
        transportCost 2 ((ν t).map Prod.fst) σ) :
    let V := EuclideanSpace ℝ (Fin d)
    let P := V × V
    let μ := gibbsMeasure volume U hZ |>.prod (stdGaussian V)
    let Ctrl_k_ext : ℕ → ℝ → ℝ := fun k t =>
      ∫ z : P, ⟪F_k k (t, z), z.1 - T_opt_k k (projIcc 0 T hT.le t) z.1⟫
    let Ctrl_ext : ℝ → ℝ := fun t =>
      ∫ z : P, ⟪W (t, z), z.1 - T_opt (projIcc 0 T hT.le t) z.1⟫ ∂μ
    IntegrableOn Ctrl_ext (Ioo 0 T) volume ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        Integrable (fun z : P => ⟪W (t, z), z.1 - T_opt (projIcc 0 T hT.le t) z.1⟫) μ) ∧
      ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T → (∀ t, 0 ≤ η t) →
        Tendsto (fun k => ∫ t in Ioo 0 T, Ctrl_k_ext k t * η t) atTop
          (𝓝 (∫ t in Ioo 0 T, Ctrl_ext t * η t)) := by
  intro V P μ Ctrl_k_ext Ctrl_ext
  let P2 := WithLp 2 P
  let ν_tp2 : Measure (ℝ × P2) := (volume.restrict (Ioo 0 T)).prod volume
  let ν_tp : Measure (ℝ × P) := (volume.restrict (Ioo 0 T)).prod volume
  let hm_toLp : Continuous (WithLp.toLp 2 : P → P2) := (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous
  let hm_ofLp : Continuous (WithLp.ofLp : P2 → P) := (WithLp.prodContinuousLinearEquiv 2 ℝ V V).continuous
  let hmp : MeasurePreserving (fun q : ℝ × P2 => (q.1, q.2.ofLp)) ν_tp2 ν_tp :=
    (MeasurePreserving.id _).prod (WithLp.volume_preserving_ofLp V V)
  let hmp_to : MeasurePreserving (fun q : ℝ × P => (q.1, WithLp.toLp 2 q.2)) ν_tp ν_tp2 :=
    (MeasurePreserving.id _).prod (WithLp.volume_preserving_toLp V V)
  let w : P → ℝ := fun z =>
    (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) *
      (((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹ * Real.exp (-(‖z.2‖ ^ 2) / 2))
  let κ := probabilityCurveKernel hT.le ν
  let f : ℝ × P → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
  let ρ : ℝ × P → ℝ := fun p => w p.2 * f p
  let F : ℝ × P → V := fun p => w p.2 • W p
  have hw_cont : Continuous w := by
    have h1 : Continuous (fun z : P => Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) :=
      (Real.continuous_exp.comp (hU.continuous.neg.comp continuous_fst)).div_const _
    have h2 : Continuous (fun z : P => ((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹ * Real.exp (-(‖z.2‖ ^ 2) / 2)) :=
      continuous_const.mul (Real.continuous_exp.comp ((((continuous_norm.pow 2).comp continuous_snd).neg).div_const 2))
    exact h1.mul h2
  have hw_pos : ∀ z : P, 0 < w z := gibbs_prod_density_pos hZ
  have hμ_eq : μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) := gibbs_prod_eq_withDensity hU hZ
  have hjoint := narrow_curve_joint_density hT.le ν μ g hg0 hmass hν
  have hf_m : Measurable f := hjoint.1
  have hf_nn : ∀ p, 0 ≤ f p := hjoint.2.1
  have hf_prop := hjoint.2.2.1
  have hf_ae_g := hjoint.2.2.2
  have hρ_m : Measurable ρ := (hw_cont.measurable.comp measurable_snd).mul hf_m
  have hρ_nn : ∀ p, 0 ≤ ρ p := fun p => mul_nonneg (hw_pos p.2).le (hf_nn p)
  have hF_m : Measurable F := (hw_cont.measurable.comp measurable_snd).smul hW
  have hν_orig : ∀ t : Icc 0 T, (ν t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ (t.1, z))) := fun t => by
    have hκt := (hf_prop t.1).2.2
    rw [probabilityCurveKernel_of_mem hT.le ν t.2] at hκt
    have hm_ft : Measurable (fun z : P => ENNReal.ofReal (f (t.1, z))) :=
      (hf_m.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    have h_wd : (μ.withDensity fun z => ENNReal.ofReal (f (t.1, z))) =
        volume.withDensity fun z => ENNReal.ofReal (w z) * ENNReal.ofReal (f (t.1, z)) := by
      rw [hμ_eq, ← withDensity_mul _ hw_cont.measurable.ennreal_ofReal hm_ft]
      rfl
    rw [← hκt]
    change (μ.withDensity fun z => ENNReal.ofReal (f (t.1, z))) = _
    rw [h_wd]
    refine withDensity_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [ρ]
    exact (ENNReal.ofReal_mul (hw_pos z).le).symm
  -- Apply `transport_stability.2` for joint `H` and strong `L²` convergence
  let ν_lp : C(Icc 0 T, ProbabilityMeasure P2) :=
    ⟨fun t => (ν t).map (WithLp.toLp 2), (ProbabilityMeasure.continuous_map hm_toLp).comp ν.continuous⟩
  let ν_k_lp : ℕ → C(Icc 0 T, ProbabilityMeasure P2) := fun k =>
    ⟨fun t => (ν_k k t).map (WithLp.toLp 2), (ProbabilityMeasure.continuous_map hm_toLp).comp (ν_k k).continuous⟩
  have hk_w2c : ∀ k (t : Icc 0 T), Tendsto (fun s => wasserstein 2 (ν_k_lp k s) (ν_k_lp k t)) (𝓝 t) (𝓝 0) := fun k =>
    w2_continuous_of_compact_smooth_density hT.le (hk_ρcd k) (hk_ρ0 k) (fun p hp => (hk_supp k p hp).1)
      (ν_k k) (hk_ν k)
  have hνk2 : ∀ k (t : Icc 0 T), (∫⁻ w : P2, ‖w‖ₑ ^ (2 : ℝ) ∂(ν_k_lp k t : Measure P2)) < ⊤ := fun k t => by
    let R₀ := max (R_bnd k) 0
    have hνk_null : (ν_k k t : Measure P) (closedBall (0 : P) R₀)ᶜ = 0 := by
      rw [hk_ν k t, withDensity_apply _ measurableSet_closedBall.compl,
        ← lintegral_indicator measurableSet_closedBall.compl,
        lintegral_congr (fun z => show (closedBall (0 : P) R₀)ᶜ.indicator
            (fun z => ENNReal.ofReal (ρ_k k (t.1, z))) z = 0 by
          by_cases hz : z ∈ (closedBall (0 : P) R₀)ᶜ
          · have hz' : z ∉ closedBall (0 : P) (R_bnd k) := fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h)
            simp [hz, (hk_supp k (t.1, z) hz').1]
          · simp [hz]),
        lintegral_zero]
    dsimp only [ν_k_lp, ContinuousMap.coe_mk]
    rw [ProbabilityMeasure.toMeasure_map,
      lintegral_map (by fun_prop) hm_toLp.measurable]
    have h_ae : ∀ᵐ z ∂(ν_k k t : Measure P), z ∈ closedBall (0 : P) R₀ := by
      rw [← compl_compl (closedBall (0 : P) R₀)]; exact compl_mem_ae_iff.mpr hνk_null
    calc (∫⁻ z : P, ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) ∂(ν_k k t : Measure P))
        ≤ ∫⁻ _ : P, ENNReal.ofReal (2 * R₀ ^ 2) ∂(ν_k k t : Measure P) := by
          refine lintegral_mono_ae (h_ae.mono fun z hz => ?_)
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 z)]
          have h1 : ‖z.1‖ ≤ R₀ := (norm_fst_le z).trans (mem_closedBall_zero_iff.mp hz)
          have h2 : ‖z.2‖ ≤ R₀ := (norm_snd_le z).trans (mem_closedBall_zero_iff.mp hz)
          calc ‖(WithLp.toLp 2 z).fst‖ ^ 2 + ‖(WithLp.toLp 2 z).snd‖ ^ 2
              ≤ R₀ ^ 2 + R₀ ^ 2 := add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)
            _ = 2 * R₀ ^ 2 := by ring
      _ = ENNReal.ofReal (2 * R₀ ^ 2) := by
          have : IsProbabilityMeasure (ν_k k t : Measure P) := (ν_k k t).prop
          rw [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hν_lp_laws : ∀ t : Icc 0 T, (ν_lp t : Measure P2) = volume.withDensity fun q => ENNReal.ofReal (ρ (t.1, q.ofLp)) := fun t => by
    dsimp only [ν_lp, ContinuousMap.coe_mk]
    rw [ProbabilityMeasure.toMeasure_map, hν_orig t]
    exact map_toLp_withDensity_eq_wc (fun z => ρ (t.1, z))
      (hρ_m.comp (measurable_const.prodMk measurable_id))
  have hνk_lp_laws : ∀ k (t : Icc 0 T), (ν_k_lp k t : Measure P2) = volume.withDensity fun q => ENNReal.ofReal (ρ_k k (t.1, q.ofLp)) := fun k t => by
    dsimp only [ν_k_lp, ContinuousMap.coe_mk]
    rw [ProbabilityMeasure.toMeasure_map, hk_ν k t]
    exact map_toLp_withDensity_eq_wc (fun z => ρ_k k (t.1, z))
      ((hk_ρcd k).continuous.comp (continuous_const.prodMk continuous_id)).measurable
  let ρs_lp : ℕ → ℝ × P2 → ℝ := fun k q => ρ_k k (q.1, q.2.ofLp)
  let ρ_lp : ℝ × P2 → ℝ := fun q => ρ (q.1, q.2.ofLp)
  have hρs_int : ∀ k, Integrable (ρs_lp k) ν_tp2 := fun k => by
    let R₀ := max (R_bnd k) 0
    obtain ⟨M_k, hM_k⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod (isCompact_closedBall (0 : P) R₀)).bddAbove_image
      (hk_ρcd k).continuous.norm.continuousOn
    let S : Set (ℝ × P2) := Ioo 0 T ×ˢ ((WithLp.ofLp : P2 → P) ⁻¹' closedBall (0 : P) R₀)
    have hS_meas : MeasurableSet S := measurableSet_Ioo.prod (measurableSet_closedBall.preimage hm_ofLp.measurable)
    have hS_fin : ν_tp2 S < ⊤ := by
      dsimp only [ν_tp2, S]
      rw [Measure.prod_prod, Measure.restrict_apply_self,
        (WithLp.volume_preserving_ofLp V V).measure_preimage measurableSet_closedBall.nullMeasurableSet]
      exact ENNReal.mul_lt_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) measure_closedBall_lt_top
    refine (((integrable_indicator_iff hS_meas).mpr (integrableOn_const (C := (1 : ℝ)) hS_fin.ne)).const_mul (max M_k 0)).mono'
      (((hk_ρcd k).continuous.comp (continuous_fst.prodMk (hm_ofLp.comp continuous_snd))).aestronglyMeasurable) ?_
    have h_ae_t : ∀ᵐ q : ℝ × P2 ∂ν_tp2, q.1 ∈ Ioo 0 T := by
      change ν_tp2 {q : ℝ × P2 | q.1 ∉ Ioo 0 T} = 0
      have hset : {q : ℝ × P2 | q.1 ∉ Ioo 0 T} = (Ioo 0 T)ᶜ ×ˢ (univ : Set P2) := by ext q; simp
      rw [hset, Measure.prod_prod, Measure.restrict_apply' measurableSet_Ioo, compl_inter_self,
        measure_empty, zero_mul]
    filter_upwards [h_ae_t] with q hqt
    dsimp only [ρs_lp]
    by_cases hqR : q.2.ofLp ∈ closedBall (0 : P) R₀
    · have hqS : q ∈ S := ⟨hqt, hqR⟩
      rw [Set.indicator_of_mem hqS, mul_one]
      exact (hM_k ⟨(q.1, q.2.ofLp), ⟨⟨hqt.1.le, hqt.2.le⟩, hqR⟩, rfl⟩).trans (le_max_left _ _)
    · have hqS : q ∉ S := fun h => hqR h.2
      have hqR' : q.2.ofLp ∉ closedBall (0 : P) (R_bnd k) := fun h => hqR (closedBall_subset_closedBall (le_max_left _ _) h)
      rw [Set.indicator_of_notMem hqS, mul_zero, (hk_supp k (q.1, q.2.ofLp) hqR').1, norm_zero]
  have hρ_int : Integrable ρ_lp ν_tp2 := by
    have hρ_tp_m : Measurable ρ := hρ_m
    have hρ_tp_int : Integrable ρ ν_tp := by
      refine ⟨hρ_tp_m.aestronglyMeasurable, ?_⟩
      change (∫⁻ p : ℝ × P, ‖ρ p‖ₑ ∂((volume.restrict (Ioo 0 T)).prod volume)) < ⊤
      have h_lin : (∫⁻ p : ℝ × P, ‖ρ p‖ₑ ∂((volume.restrict (Ioo 0 T)).prod volume)) =
          ∫⁻ t : ℝ, ∫⁻ z : P, ENNReal.ofReal (ρ (t, z)) ∂volume ∂volume.restrict (Ioo 0 T) := by
        rw [lintegral_prod _ hρ_tp_m.eNorm.aemeasurable]
        refine lintegral_congr fun t => lintegral_congr fun z => ?_
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hρ_nn _)]
      have hslice : ∀ t : ℝ, (∫⁻ z : P, ENNReal.ofReal (ρ (t, z))) = 1 := fun t => by
        have hm_f : Measurable (fun z : P => f (t, z)) := hf_m.comp (measurable_const.prodMk measurable_id)
        have h_eq : (∫⁻ z : P, ENNReal.ofReal (ρ (t, z))) =
            ∫⁻ z : P, ENNReal.ofReal (w z) * ENNReal.ofReal (f (t, z)) := by
          refine lintegral_congr fun z => ?_
          dsimp only [ρ]; exact ENNReal.ofReal_mul (hw_pos z).le
        have hwd := lintegral_withDensity_eq_lintegral_mul₀ (μ := volume)
          hw_cont.measurable.ennreal_ofReal.aemeasurable hm_f.ennreal_ofReal.aemeasurable
        simp only [Pi.mul_apply] at hwd
        rw [h_eq, ← hwd, ← hμ_eq]
        have h_int_f := (hf_prop t).1
        rw [← ofReal_integral_eq_lintegral_ofReal h_int_f (Eventually.of_forall fun _ => hf_nn _),
          (hf_prop t).2.1, ENNReal.ofReal_one]
      simp_rw [hslice] at h_lin
      rw [h_lin, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, one_mul]
      exact ENNReal.ofReal_lt_top
    exact hmp.integrable_comp_of_integrable hρ_tp_int
  have hρ_toL1 : Tendsto (fun k => (hρs_int k).toL1 (ρs_lp k)) atTop (𝓝 (hρ_int.toL1 ρ_lp)) := by
    obtain ⟨C_mom, hC_mom_fin, hν_mom_bd, _⟩ :=
      eventually_bounded_second_moments_of_uniform_wasserstein
        (fun k t => (ν_k k t).map (WithLp.toLp 2)) (fun t => (ν t).map (WithLp.toLp 2))
        hν2 hν_w2c hk_w2_sup
    have hρ_wt_int : Integrable (fun p : ℝ × P => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρ p) ν_tp := by
      have hm_wt : Measurable (fun p : ℝ × P => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρ p) :=
        (((measurable_const.add ((measurable_fst.comp measurable_snd).norm.pow_const 2)).add
          ((measurable_snd.comp measurable_snd).norm.pow_const 2))).mul hρ_m
      refine ⟨hm_wt.aestronglyMeasurable, ?_⟩
      change (∫⁻ p : ℝ × P, ‖(1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρ p‖ₑ ∂((volume.restrict (Ioo 0 T)).prod volume)) < ⊤
      have h_lin : (∫⁻ p : ℝ × P, ‖(1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρ p‖ₑ
            ∂((volume.restrict (Ioo 0 T)).prod volume)) =
          ∫⁻ t : ℝ, ∫⁻ z : P, ENNReal.ofReal ((1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * ρ (t, z))
            ∂volume ∂volume.restrict (Ioo 0 T) := by
        rw [lintegral_prod _ hm_wt.eNorm.aemeasurable]
        refine lintegral_congr fun t => lintegral_congr fun z => ?_
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hρ_nn _))]
      have h_slice : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 T),
          (∫⁻ z : P, ENNReal.ofReal ((1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * ρ (t, z))) ≤ 1 + C_mom := by
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
        let ts : Icc 0 T := ⟨t, Ioo_subset_Icc_self ht⟩
        have h_eq : (∫⁻ z : P, ENNReal.ofReal ((1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * ρ (t, z))) =
            ∫⁻ z : P, ENNReal.ofReal (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂(ν ts : Measure P) := by
          have hm_w : Measurable (fun z : P => ENNReal.ofReal (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) :=
            ((measurable_const.add (measurable_fst.norm.pow_const 2)).add
              (measurable_snd.norm.pow_const 2)).ennreal_ofReal
          have hm_ρt : Measurable (fun z : P => ρ (t, z)) := hρ_m.comp (measurable_const.prodMk measurable_id)
          have hwd := lintegral_withDensity_eq_lintegral_mul₀ (μ := volume)
            hm_ρt.ennreal_ofReal.aemeasurable hm_w.aemeasurable
          simp only [Pi.mul_apply] at hwd
          have hν_t : (ν ts : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ (t, z))) := hν_orig ts
          rw [hν_t, hwd]
          refine lintegral_congr fun z => ?_
          rw [← ENNReal.ofReal_mul (hρ_nn _), mul_comm]
        rw [h_eq]
        have h1 : (∫⁻ z : P, ENNReal.ofReal (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂(ν ts : Measure P)) =
            1 + (∫⁻ w : P2, ‖w‖ₑ ^ (2 : ℝ) ∂(ν_lp ts : Measure P2)) := by
          dsimp only [ν_lp, ContinuousMap.coe_mk]
          rw [ProbabilityMeasure.toMeasure_map,
            lintegral_map (by fun_prop) hm_toLp.measurable]
          have : IsProbabilityMeasure (ν ts : Measure P) := (ν ts).prop
          have hpt : (fun z : P => ENNReal.ofReal (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) =
              fun z : P => (1 : ℝ≥0∞) + ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) := funext fun z => by
            rw [← ENNReal.ofReal_one, ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
              WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 z),
              ← ENNReal.ofReal_add zero_le_one (add_nonneg (sq_nonneg _) (sq_nonneg _)), add_assoc]
            rfl
          rw [hpt, lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
        rw [h1]
        exact add_le_add le_rfl (hν_mom_bd ts)
      rw [h_lin]
      refine lt_of_le_of_lt (lintegral_mono_ae h_slice) ?_
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨by norm_num, hC_mom_fin⟩) ENNReal.ofReal_lt_top
    have hρk_wt_int : ∀ k, Integrable (fun p : ℝ × P => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρ_k k p) ν_tp := by
      intro k
      let R₀ := max (R_bnd k) 0
      obtain ⟨M_k, hM_k⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod (isCompact_closedBall (0 : P) R₀)).bddAbove_image
        (hk_ρcd k).continuous.norm.continuousOn
      let S : Set (ℝ × P) := Ioo 0 T ×ˢ closedBall (0 : P) R₀
      have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_closedBall
      have hS_fin : ν_tp S < ⊤ := by
        dsimp only [ν_tp, S]; rw [Measure.prod_prod, Measure.restrict_apply_self]
        exact ENNReal.mul_lt_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) measure_closedBall_lt_top
      have hm_w : Continuous (fun p : ℝ × P => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρ_k k p) :=
        ((continuous_const.add ((continuous_norm.pow 2).comp (continuous_fst.comp continuous_snd))).add
          ((continuous_norm.pow 2).comp (continuous_snd.comp continuous_snd))).mul (hk_ρcd k).continuous
      refine (((integrable_indicator_iff hS_meas).mpr (integrableOn_const (C := (1 : ℝ)) hS_fin.ne)).const_mul
        ((1 + R₀ ^ 2 + R₀ ^ 2) * max M_k 0)).mono' hm_w.aestronglyMeasurable ?_
      have h_ae_t : ∀ᵐ p : ℝ × P ∂ν_tp, p.1 ∈ Ioo 0 T := by
        change ν_tp {p : ℝ × P | p.1 ∉ Ioo 0 T} = 0
        have hset : {p : ℝ × P | p.1 ∉ Ioo 0 T} = (Ioo 0 T)ᶜ ×ˢ (univ : Set P) := by ext p; simp
        rw [hset, Measure.prod_prod, Measure.restrict_apply' measurableSet_Ioo, compl_inter_self,
          measure_empty, zero_mul]
      filter_upwards [h_ae_t] with p hpt
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hk_ρ0 k p))]
      by_cases hpR : p.2 ∈ closedBall (0 : P) R₀
      · rw [Set.indicator_of_mem (⟨hpt, hpR⟩ : p ∈ S), mul_one]
        have h1 : ‖p.2.1‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
          ((norm_fst_le p.2).trans (mem_closedBall_zero_iff.mp hpR)) 2
        have h2 : ‖p.2.2‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
          ((norm_snd_le p.2).trans (mem_closedBall_zero_iff.mp hpR)) 2
        have h3 : ρ_k k p ≤ max M_k 0 := by
          have hnorm : ‖ρ_k k p‖ ≤ max M_k 0 :=
            (hM_k ⟨p, ⟨⟨hpt.1.le, hpt.2.le⟩, hpR⟩, rfl⟩).trans (le_max_left M_k 0)
          rwa [Real.norm_of_nonneg (hk_ρ0 k p)] at hnorm
        exact mul_le_mul (by linarith) h3 (hk_ρ0 k p) (by positivity)
      · have hpR' : p.2 ∉ closedBall (0 : P) (R_bnd k) := fun h => hpR (closedBall_subset_closedBall (le_max_left _ _) h)
        rw [Set.indicator_of_notMem (show p ∉ S from fun h => hpR h.2), mul_zero, (hk_supp k p hpR').1, mul_zero]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hk_wtL1 (fun _ => norm_nonneg _) fun k => ?_
    rw [← Integrable.toL1_sub (ρs_lp k) ρ_lp (hρs_int k) hρ_int, L1.norm_of_fun_eq_integral_norm]
    have heq_int : (∫ q : ℝ × P2, ‖(ρs_lp k - ρ_lp) q‖ ∂ν_tp2) =
        ∫ p : ℝ × P, |ρ_k k p - ρ p| ∂ν_tp := by
      have h_emb : MeasurableEmbedding (fun q : ℝ × P2 => (q.1, q.2.ofLp)) :=
        MeasurableEmbedding.id.prodMap (WithLp.prodContinuousLinearEquiv 2 ℝ V V).toHomeomorph.measurableEmbedding
      rw [← hmp.integral_comp h_emb (fun p : ℝ × P => |ρ_k k p - ρ p|)]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp [ρs_lp, ρ_lp, Real.norm_eq_abs]
    have h_diff_wt : Integrable (fun p : ℝ × P => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_k k p - ρ p|) ν_tp := by
      have hm_abs : AEStronglyMeasurable (fun p : ℝ × P => |ρ_k k p - ρ p|) ν_tp := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hk_ρcd k).continuous.aestronglyMeasurable.sub hρ_m.aestronglyMeasurable).norm
      refine ((hρk_wt_int k).add hρ_wt_int).mono'
        (((continuous_const.add ((continuous_norm.pow 2).comp (continuous_fst.comp continuous_snd))).add
          ((continuous_norm.pow 2).comp (continuous_snd.comp continuous_snd))).aestronglyMeasurable.mul hm_abs)
        (Eventually.of_forall fun p => ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
      have htri : |ρ_k k p - ρ p| ≤ ρ_k k p + ρ p := by
        rw [abs_le]; exact ⟨by linarith [hk_ρ0 k p, hρ_nn p], by linarith [hk_ρ0 k p, hρ_nn p]⟩
      calc (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_k k p - ρ p|
          ≤ (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * (ρ_k k p + ρ p) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρ_k k p + (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ρ p := by ring
    have h_abs_int : Integrable (fun p : ℝ × P => |ρ_k k p - ρ p|) ν_tp := by
      have hm_abs : AEStronglyMeasurable (fun p : ℝ × P => |ρ_k k p - ρ p|) ν_tp := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hk_ρcd k).continuous.aestronglyMeasurable.sub hρ_m.aestronglyMeasurable).norm
      exact h_diff_wt.mono' hm_abs
        (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_abs]
          exact le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [sq_nonneg ‖p.2.1‖, sq_nonneg ‖p.2.2‖]))
    have h_le_tp : (∫ p : ℝ × P, |ρ_k k p - ρ p| ∂ν_tp) ≤
        ∫ p : ℝ × P, (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_k k p - ρ p| ∂ν_tp :=
      integral_mono h_abs_int h_diff_wt fun p =>
        le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [sq_nonneg ‖p.2.1‖, sq_nonneg ‖p.2.2‖])
    rw [heq_int]
    refine h_le_tp.trans_eq ?_
    dsimp only [ν_tp]
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
  obtain ⟨Hs, H, hHs_sm, hH_sm, hHs_opt, hH_opt, hHs_mem, hH_mem, hdisp_tend, _⟩ :=
    (transport_stability σ hσ2).2 T hT.le ν_k_lp ν_lp hνk2 (fun t => hν2 t) hk_w2c (fun t => hν_w2c t) hk_w2_sup hρs_int hρ_int
      (fun k t => Eventually.of_forall fun _ => hk_ρ0 k _)
      (fun t => Eventually.of_forall fun _ => hρ_nn _)
      hνk_lp_laws hν_lp_laws hρ_toL1
  -- Strong `L²` convergence of normalized currents on `ℝ × P2`
  let G_k_lp : ℕ → ℝ × P2 → V := fun k q => (Real.sqrt (ρ_k k (q.1, q.2.ofLp)))⁻¹ • F_k k (q.1, q.2.ofLp)
  let G_lp : ℝ × P2 → V := fun q => (Real.sqrt (ρ (q.1, q.2.ofLp)))⁻¹ • F (q.1, q.2.ofLp)
  have hG_k_lp : ∀ k, MemLp (G_k_lp k) 2 ν_tp2 := fun k =>
    memLp_two_of_finite_action_density
      ((hk_ρcd k).continuous.measurable) ((hk_Fcd k).continuous.measurable)
      (hk_ρ0 k) (hk_vac k) (hk_act k)
  have hG_tendsto : Tendsto (fun k => eLpNorm (fun q : ℝ × P2 => G_k_lp k q - G_lp q) 2 ν_tp2) atTop (𝓝 0) := by
    have h_rew : ∀ k, eLpNorm (fun q : ℝ × P2 => G_k_lp k q - G_lp q) 2 ν_tp2 =
        eLpNorm (fun p : ℝ × P => (Real.sqrt (ρ_k k p))⁻¹ • F_k k p -
          (Real.sqrt (ρ p))⁻¹ • F p) 2 ν_tp := fun k => by
      have hm_diff : Measurable (fun p : ℝ × P => (Real.sqrt (ρ_k k p))⁻¹ • F_k k p -
          (Real.sqrt (ρ p))⁻¹ • F p) :=
        (((Real.continuous_sqrt.measurable.comp (hk_ρcd k).continuous.measurable).inv).smul (hk_Fcd k).continuous.measurable).sub
          (((Real.continuous_sqrt.measurable.comp hρ_m).inv).smul hF_m)
      exact eLpNorm_comp_measurePreserving hm_diff.aestronglyMeasurable hmp
    simp_rw [h_rew]
    exact hk_eLp
  have hG_lp : MemLp G_lp 2 ν_tp2 := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hG_tendsto.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ≥0∞) < 1)))
    have hdiff_mem : MemLp (fun q : ℝ × P2 => G_k_lp N q - G_lp q) 2 ν_tp2 :=
      (hN N le_rfl).trans (by norm_num)
    have h_eq : (fun q : ℝ × P2 => G_k_lp N q - (G_k_lp N q - G_lp q)) = G_lp :=
      funext fun q => sub_sub_cancel _ _
    exact h_eq ▸ (hG_k_lp N).sub hdiff_mem
  -- Identify `Ctrl_k_ext` and `Ctrl_ext` with `⟪G_k_lp, D_k_lp⟫` and `⟪G_lp, D_lp⟫`
  let D_k_lp : ℕ → ℝ × P2 → V := fun k q =>
    Real.sqrt (ρ_k k (q.1, q.2.ofLp)) • (q.2.fst - Hs k (projIcc 0 T hT.le q.1, q.2.fst))
  let D_lp : ℝ × P2 → V := fun q =>
    Real.sqrt (ρ (q.1, q.2.ofLp)) • (q.2.fst - H (projIcc 0 T hT.le q.1, q.2.fst))
  have hsp_orig_ac : ∀ t : Icc 0 T, ((ν t).map Prod.fst : Measure V) ≪ volume := fun t =>
    spatial_marginal_ac_of_density hU hZ (ν t) (g t) (hν t)
  have hsp_k_ac : ∀ k (t : Icc 0 T), ((ν_k k t).map Prod.fst : Measure V) ≪ volume := fun k t => by
    have h1 : ((ν_k_lp k t).map (fun z : P2 => z.fst) : Measure V) ≪ volume := by
      refine spatial_marginal_absolutelyContinuous_of_phase (ν_k_lp k t) ?_
      rw [hνk_lp_laws k t]
      exact withDensity_absolutelyContinuous _ _
    have hrew : ((ν_k_lp k t).map (fun z : P2 => z.fst) : Measure V) =
        ((ν_k k t).map Prod.fst : Measure V) := by
      dsimp only [ν_k_lp, ContinuousMap.coe_mk]
      rw [ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map,
        Measure.map_map (WithLp.continuous_fst 2 V V).measurable hm_toLp.measurable]
      rfl
    rwa [hrew] at h1
  have hsp_orig_mom2 : ∀ t : Icc 0 T, (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure V)) < ⊤ := fun t => by
    have hrew : ((ν_lp t).map (fun z : P2 => z.fst) : Measure V) = ((ν t).map Prod.fst : Measure V) := by
      dsimp only [ν_lp, ContinuousMap.coe_mk]
      rw [ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map,
        Measure.map_map (WithLp.continuous_fst 2 V V).measurable hm_toLp.measurable]
      rfl
    dsimp only [ν_lp, ContinuousMap.coe_mk] at hrew
    rw [← hrew, ProbabilityMeasure.toMeasure_map,
      lintegral_map (by fun_prop) (WithLp.continuous_fst 2 V V).measurable]
    refine lt_of_le_of_lt (lintegral_mono fun w => ?_) (hν2 t)
    rw [eNorm_two_withLp_prod w]
    exact le_self_add
  have hsp_k_mom2 : ∀ k (t : Icc 0 T), (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂((ν_k k t).map Prod.fst : Measure V)) < ⊤ := fun k t => by
    have hrew : ((ν_k_lp k t).map (fun z : P2 => z.fst) : Measure V) = ((ν_k k t).map Prod.fst : Measure V) := by
      dsimp only [ν_k_lp, ContinuousMap.coe_mk]
      rw [ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map,
        Measure.map_map (WithLp.continuous_fst 2 V V).measurable hm_toLp.measurable]
      rfl
    dsimp only [ν_k_lp, ContinuousMap.coe_mk] at hrew
    rw [← hrew, ProbabilityMeasure.toMeasure_map,
      lintegral_map (by fun_prop) (WithLp.continuous_fst 2 V V).measurable]
    refine lt_of_le_of_lt (lintegral_mono fun w => ?_) (hνk2 k t)
    rw [eNorm_two_withLp_prod w]
    exact le_self_add
  have hTk_ae : ∀ k (t : Icc 0 T),
      T_opt_k k t =ᵐ[((ν_k k t).map Prod.fst : Measure V)] fun x => Hs k (t, x) := fun k t => by
    have hrew_pm : (ν_k_lp k t).map (fun z : P2 => z.fst) = (ν_k k t).map Prod.fst := by
      refine ProbabilityMeasure.toMeasure_injective ?_
      dsimp only [ν_k_lp, ContinuousMap.coe_mk]
      rw [ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map,
        Measure.map_map (WithLp.continuous_fst 2 V V).measurable hm_toLp.measurable]
      rfl
    obtain ⟨_, _, _, _, huniq⟩ := exists_optimal_map_ae_unique ((ν_k k t).map Prod.fst) σ
      (hsp_k_mom2 k t) hσ2 (hsp_k_ac k t)
    have h1 := huniq (T_opt_k k t) (hTk_meas k t) (hTk_push k t) (hTk_opt k t)
    have h2 := huniq (fun x => Hs k (t, x)) ((hHs_sm k).measurable.comp (measurable_const.prodMk measurable_id))
      (by rw [← hrew_pm]; exact (hHs_opt k t).1) (by rw [← hrew_pm]; exact (hHs_opt k t).2)
    exact h1.trans h2.symm
  have hT_ae : ∀ t : Icc 0 T,
      T_opt t =ᵐ[((ν t).map Prod.fst : Measure V)] fun x => H (t, x) := fun t => by
    have hrew_pm : (ν_lp t).map (fun z : P2 => z.fst) = (ν t).map Prod.fst := by
      refine ProbabilityMeasure.toMeasure_injective ?_
      dsimp only [ν_lp, ContinuousMap.coe_mk]
      rw [ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map,
        Measure.map_map (WithLp.continuous_fst 2 V V).measurable hm_toLp.measurable]
      rfl
    obtain ⟨_, _, _, _, huniq⟩ := exists_optimal_map_ae_unique ((ν t).map Prod.fst) σ
      (hsp_orig_mom2 t) hσ2 (hsp_orig_ac t)
    have h1 := huniq (T_opt t) (hT_meas t) (hT_push t) (hT_opt t)
    have h2 := huniq (fun x => H (t, x)) (hH_sm.measurable.comp (measurable_const.prodMk measurable_id))
      (by rw [← hrew_pm]; exact (hH_opt t).1) (by rw [← hrew_pm]; exact (hH_opt t).2)
    exact h1.trans h2.symm
  have h_ctrlk_eq : ∀ k (t : ℝ), t ∈ Ioo 0 T →
      (∫ w : P2, ⟪G_k_lp k (t, w), D_k_lp k (t, w)⟫) = Ctrl_k_ext k t := fun k t ht => by
    let ts := projIcc 0 T hT.le t
    have hts_val : ts.1 = t := congrArg Subtype.val (projIcc_of_mem hT.le (Ioo_subset_Icc_self ht))
    have h_ae_z : ∀ᵐ z : P ∂volume, T_opt_k k ts z.1 = Hs k (ts, z.1) ∨ ρ_k k (t, z) = 0 := by
      have h_fst_ae : ∀ᵐ z : P ∂(ν_k k ts : Measure P), T_opt_k k ts z.1 = Hs k (ts, z.1) := by
        have hq : ((ν_k k ts).map Prod.fst : Measure V) = (ν_k k ts : Measure P).map Prod.fst := by
          rw [ProbabilityMeasure.toMeasure_map]
        have hTk_map : T_opt_k k ts =ᵐ[(ν_k k ts : Measure P).map Prod.fst] fun x => Hs k (ts, x) := by
          rw [← hq]; exact hTk_ae k ts
        exact (⟨measurable_fst.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩ :
          MeasureTheory.QuasiMeasurePreserving Prod.fst (ν_k k ts : Measure P) ((ν_k k ts : Measure P).map Prod.fst)).ae hTk_map
      have hm_ρt : Measurable (fun z : P => ENNReal.ofReal (ρ_k k (t, z))) :=
        ((hk_ρcd k).continuous.comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
      rw [hk_ν k ts, hts_val, ae_withDensity_iff hm_ρt] at h_fst_ae
      filter_upwards [h_fst_ae] with z hz
      by_cases hρ0 : ρ_k k (t, z) = 0
      · exact Or.inr hρ0
      · have hρp : 0 < ρ_k k (t, z) := lt_of_le_of_ne (hk_ρ0 k _) (Ne.symm hρ0)
        exact Or.inl (hz (ENNReal.ofReal_pos.mpr hρp).ne')
    have hm_gd : Measurable (fun w : P2 => ⟪G_k_lp k (t, w), D_k_lp k (t, w)⟫) := by
      have hm1 : Measurable (fun w : P2 => G_k_lp k (t, w)) :=
        (((Real.continuous_sqrt.measurable.comp ((hk_ρcd k).continuous.comp (continuous_const.prodMk hm_ofLp)).measurable).inv).smul
          ((hk_Fcd k).continuous.comp (continuous_const.prodMk hm_ofLp)).measurable)
      have hm2 : Measurable (fun w : P2 => D_k_lp k (t, w)) :=
        (Real.continuous_sqrt.measurable.comp ((hk_ρcd k).continuous.comp (continuous_const.prodMk hm_ofLp)).measurable).smul
          ((WithLp.continuous_fst 2 V V).measurable.sub
            ((hHs_sm k).measurable.comp ((measurable_const : Measurable fun _ : P2 => ts).prodMk
              (WithLp.continuous_fst 2 V V).measurable)))
      exact continuous_inner.measurable.comp (hm1.prodMk hm2)
    have h_rew_vp : (∫ w : P2, ⟪G_k_lp k (t, w), D_k_lp k (t, w)⟫) =
        ∫ z : P, ⟪G_k_lp k (t, WithLp.toLp 2 z), D_k_lp k (t, WithLp.toLp 2 z)⟫ := by
      conv_lhs => rw [(WithLp.volume_preserving_toLp V V).map_eq.symm]
      rw [integral_map hm_toLp.measurable.aemeasurable hm_gd.aestronglyMeasurable]
    rw [h_rew_vp]
    refine integral_congr_ae ?_
    filter_upwards [h_ae_z] with z hz
    dsimp only [G_k_lp, D_k_lp]
    change ⟪(Real.sqrt (ρ_k k (t, z)))⁻¹ • F_k k (t, z),
        Real.sqrt (ρ_k k (t, z)) • (z.1 - Hs k (ts, z.1))⟫ =
      ⟪F_k k (t, z), z.1 - T_opt_k k ts z.1⟫
    by_cases hρ0 : ρ_k k (t, z) = 0
    · simp [hk_vac k _ hρ0]
    · have hρp : 0 < ρ_k k (t, z) := lt_of_le_of_ne (hk_ρ0 k _) (Ne.symm hρ0)
      have hsq : Real.sqrt (ρ_k k (t, z)) ≠ 0 := (Real.sqrt_pos.mpr hρp).ne'
      have heq_TH : T_opt_k k ts z.1 = Hs k (ts, z.1) := hz.resolve_right hρ0
      rw [heq_TH, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hsq, one_mul]
  -- Slice integrability and a.e. identification of `Ctrl_ext` with `∫ w : P2, ⟪G_lp (t, w), D_lp (t, w)⟫`
  have hprod_int : Integrable (fun q : ℝ × P2 => ⟪G_lp q, D_lp q⟫) ν_tp2 :=
    integrable_inner_memLp_two_wc hG_lp hH_mem
  have hprod_n_int : ∀ k, Integrable (fun q : ℝ × P2 => ⟪G_k_lp k q, D_k_lp k q⟫) ν_tp2 := fun k =>
    integrable_inner_memLp_two_wc (hG_k_lp k) (hHs_mem k)
  have hCtrl_int_lim : IntegrableOn (fun t => ∫ w : P2, ⟪G_lp (t, w), D_lp (t, w)⟫) (Ioo 0 T) volume :=
    hprod_int.integral_prod_left
  have h_ae_t_control : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 T),
      (∫⁻ z : P, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f (t, z)) ∂μ) < ⊤ := by
    have hm_W : Measurable (fun p : ℝ × P => (‖W p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f p)) :=
      ((hW.eNorm.pow_const 2).div (hf_m.ennreal_ofReal))
    have h_ae_eq : (fun t : ℝ => ∫⁻ z : P, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f (t, z)) ∂μ) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t : ℝ => ∫⁻ z : P, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => lintegral_congr_ae ?_
      have hts_eq : (projIcc 0 T hT.le t).1 = t :=
        congrArg Subtype.val (projIcc_of_mem hT.le (Ioo_subset_Icc_self ht))
      filter_upwards [hf_ae_g (projIcc 0 T hT.le t)] with z hz
      have hf_eq : f (t, z) = g (projIcc 0 T hT.le t) z := by
        dsimp only [f]
        conv_lhs => rw [← hts_eq]
        exact hz
      rw [hf_eq]
    have hfin_f : (∫⁻ t : ℝ, ∫⁻ z : P, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f (t, z)) ∂μ
        ∂volume.restrict (Ioo 0 T)) < ⊤ := by
      rwa [lintegral_congr_ae h_ae_eq]
    exact ae_lt_top (hm_W.lintegral_prod_right') hfin_f.ne
  have h_ae_t_slice : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 T),
      Integrable (fun w : P2 => ⟪G_lp (t, w), D_lp (t, w)⟫) volume :=
    hprod_int.prod_right_ae
  have h_ae_t_all : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 T),
      Integrable (fun z : P => ⟪W (t, z), z.1 - T_opt (projIcc 0 T hT.le t) z.1⟫) μ ∧
      Ctrl_ext t = ∫ w : P2, ⟪G_lp (t, w), D_lp (t, w)⟫ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h_ae_t_control, h_ae_t_slice]
      with t ht hctrl_t hslice_t
    let ts := projIcc 0 T hT.le t
    have h_ae_W0 : ∀ᵐ z : P ∂μ, f (t, z) = 0 → W (t, z) = 0 := by
      have h_z_lt : ∀ᵐ z : P ∂μ, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f (t, z)) < ⊤ := by
        refine ae_lt_top ?_ hctrl_t.ne
        exact (((hW.comp (measurable_const.prodMk measurable_id)).eNorm.pow_const 2).div
          ((hf_m.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal))
      filter_upwards [h_z_lt] with z hz hfz
      by_contra hW0
      have hpos : (0 : ℝ≥0∞) < (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 := by
        rw [pos_iff_ne_zero]; simp [hW0]
      rw [hfz, ENNReal.ofReal_zero, ENNReal.div_zero hpos.ne'] at hz
      exact lt_irrefl ⊤ hz
    have h_ae_TH : ∀ᵐ z : P ∂μ, f (t, z) ≠ 0 → T_opt ts z.1 = H (ts, z.1) := by
      have h_fst_ae : ∀ᵐ z : P ∂(ν ts : Measure P), T_opt ts z.1 = H (ts, z.1) := by
        have hq : ((ν ts).map Prod.fst : Measure V) = (ν ts : Measure P).map Prod.fst := by
          rw [ProbabilityMeasure.toMeasure_map]
        have hT_map : T_opt ts =ᵐ[(ν ts : Measure P).map Prod.fst] fun x => H (ts, x) := by
          rw [← hq]; exact hT_ae ts
        exact (⟨measurable_fst.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩ :
          MeasureTheory.QuasiMeasurePreserving Prod.fst (ν ts : Measure P) ((ν ts : Measure P).map Prod.fst)).ae hT_map
      have hκ_eq : (ν ts : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (f (t, z))) := by
        have hk := (hf_prop t).2.2
        have hκts : κ t = (ν ts : Measure P) := rfl
        rw [← hκts]; exact hk.symm
      have hm_ft : Measurable (fun z : P => ENNReal.ofReal (f (t, z))) :=
        (hf_m.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
      rw [hκ_eq, ae_withDensity_iff hm_ft] at h_fst_ae
      filter_upwards [h_fst_ae] with z hz hfz
      have hfp : 0 < f (t, z) := lt_of_le_of_ne (hf_nn _) (Ne.symm hfz)
      exact hz (ENNReal.ofReal_pos.mpr hfp).ne'
    have h_ae_eq_inner : (fun z : P => ⟪W (t, z), z.1 - T_opt ts z.1⟫) =ᵐ[μ]
        fun z : P => ⟪W (t, z), z.1 - H (ts, z.1)⟫ := by
      filter_upwards [h_ae_W0, h_ae_TH] with z hzW hzT
      by_cases hfz : f (t, z) = 0
      · rw [hzW hfz, inner_zero_left, inner_zero_left]
      · rw [hzT hfz]
    have h_ae_eq_vol : ∀ᵐ z : P ∂volume,
        w z * ⟪W (t, z), z.1 - H (ts, z.1)⟫ =
          ⟪G_lp (t, WithLp.toLp 2 z), D_lp (t, WithLp.toLp 2 z)⟫ := by
      have h_ae_W0_vol : ∀ᵐ z : P ∂volume, f (t, z) = 0 → W (t, z) = 0 := by
        rw [hμ_eq, ae_withDensity_iff hw_cont.measurable.ennreal_ofReal] at h_ae_W0
        filter_upwards [h_ae_W0] with z hz
        exact hz (ENNReal.ofReal_pos.mpr (hw_pos z)).ne'
      filter_upwards [h_ae_W0_vol] with z hzW
      dsimp only [G_lp, D_lp, F, ρ]
      change w z * ⟪W (t, z), z.1 - H (ts, z.1)⟫ =
        ⟪(Real.sqrt (w z * f (t, z)))⁻¹ • (w z • W (t, z)),
          Real.sqrt (w z * f (t, z)) • (z.1 - H (ts, z.1))⟫
      by_cases hfz : f (t, z) = 0
      · rw [hzW hfz, inner_zero_left, mul_zero, smul_zero, smul_zero, inner_zero_left]
      · have hfp : 0 < w z * f (t, z) := mul_pos (hw_pos z) (lt_of_le_of_ne (hf_nn _) (Ne.symm hfz))
        have hsq : Real.sqrt (w z * f (t, z)) ≠ 0 := (Real.sqrt_pos.mpr hfp).ne'
        rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hsq, one_mul,
          real_inner_smul_left]
    have h_slice_P : Integrable (fun z : P => ⟪G_lp (t, WithLp.toLp 2 z), D_lp (t, WithLp.toLp 2 z)⟫) volume :=
      (WithLp.volume_preserving_toLp V V).integrable_comp_of_integrable hslice_t
    have h_wW_int : Integrable (fun z : P => w z * ⟪W (t, z), z.1 - H (ts, z.1)⟫) volume :=
      h_slice_P.congr (h_ae_eq_vol.mono fun _ h => h.symm)
    have h_W_H_int : Integrable (fun z : P => ⟪W (t, z), z.1 - H (ts, z.1)⟫) μ := by
      rw [hμ_eq, integrable_withDensity_iff_integrable_smul₀' hw_cont.measurable.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact h_wW_int.congr (Eventually.of_forall fun z => by
        dsimp only
        rw [ENNReal.toReal_ofReal (hw_pos z).le, smul_eq_mul])
    have h_W_T_int : Integrable (fun z : P => ⟪W (t, z), z.1 - T_opt ts z.1⟫) μ :=
      h_W_H_int.congr h_ae_eq_inner.symm
    have h_eq_ctrl : Ctrl_ext t = ∫ w : P2, ⟪G_lp (t, w), D_lp (t, w)⟫ := by
      dsimp only [Ctrl_ext]
      rw [integral_congr_ae h_ae_eq_inner, hμ_eq,
        integral_withDensity_eq_integral_toReal_smul₀ hw_cont.measurable.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have heq1 : (∫ z : P, (ENNReal.ofReal (w z)).toReal • ⟪W (t, z), z.1 - H (ts, z.1)⟫) =
          ∫ z : P, w z * ⟪W (t, z), z.1 - H (ts, z.1)⟫ := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (hw_pos z).le, smul_eq_mul]
      have hm_gd_lim : Measurable (fun w : P2 => ⟪G_lp (t, w), D_lp (t, w)⟫) := by
        have hm1 : Measurable (fun w : P2 => G_lp (t, w)) :=
          ((Real.continuous_sqrt.measurable.comp (hρ_m.comp (measurable_const.prodMk hm_ofLp.measurable))).inv).smul
            (hF_m.comp (measurable_const.prodMk hm_ofLp.measurable))
        have hm2 : Measurable (fun w : P2 => D_lp (t, w)) :=
          (Real.continuous_sqrt.measurable.comp (hρ_m.comp (measurable_const.prodMk hm_ofLp.measurable))).smul
            ((WithLp.continuous_fst 2 V V).measurable.sub
              (hH_sm.measurable.comp ((measurable_const : Measurable fun _ : P2 => ts).prodMk
                (WithLp.continuous_fst 2 V V).measurable)))
        exact continuous_inner.measurable.comp (hm1.prodMk hm2)
      rw [heq1, integral_congr_ae h_ae_eq_vol]
      conv_rhs => rw [(WithLp.volume_preserving_toLp V V).map_eq.symm]
      rw [integral_map hm_toLp.measurable.aemeasurable hm_gd_lim.aestronglyMeasurable]
    exact ⟨h_W_T_int, h_eq_ctrl⟩
  have hCtrl_int : IntegrableOn Ctrl_ext (Ioo 0 T) volume :=
    hCtrl_int_lim.congr (h_ae_t_all.mono fun _ h => h.2.symm)
  have hCtrl_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun z : P => ⟪W (t, z), z.1 - T_opt (projIcc 0 T hT.le t) z.1⟫) μ :=
    h_ae_t_all.mono fun _ h => h.1
  refine And.intro hCtrl_int (And.intro hCtrl_ae ?_)
  intro η hη_cd hη_supp hη_sub hη_nn
  -- `L¹(η)` convergence from strong `L²` convergence of normalized currents and displacements
  have hnorm_tend : ∀ {g_n : ℕ → ℝ × P2 → V},
      (∀ k, MemLp (g_n k) 2 ν_tp2) →
      Tendsto (fun k => eLpNorm (g_n k) 2 ν_tp2) atTop (𝓝 0) →
      Tendsto (fun k => ∫ q : ℝ × P2, ‖g_n k q‖ ^ 2 ∂ν_tp2) atTop (𝓝 0) := by
    intro g_n hg_n h_eLp
    have h_eq : ∀ k : ℕ, (∫ q : ℝ × P2, ‖g_n k q‖ ^ 2 ∂ν_tp2) = (eLpNorm (g_n k) 2 ν_tp2).toReal ^ 2 := fun k => by
      have hint : Integrable (fun q : ℝ × P2 => ‖g_n k q‖ ^ 2) ν_tp2 :=
        (memLp_two_iff_integrable_sq_norm (hg_n k).aestronglyMeasurable).mp (hg_n k)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (hg_n k).aestronglyMeasurable,
        ENNReal.toReal_ofNat]
      have hlin : (∫⁻ q : ℝ × P2, ‖g_n k q‖ₑ ^ (2 : ℝ) ∂ν_tp2) =
          ENNReal.ofReal (∫ q : ℝ × P2, ‖g_n k q‖ ^ 2 ∂ν_tp2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
        refine lintegral_congr fun q => ?_
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [one_div, hlin, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _)
          (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
        ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _),
        ← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    simp_rw [h_eq]
    have h_toReal : Tendsto (fun k => (eLpNorm (g_n k) 2 ν_tp2).toReal) atTop (𝓝 0) := by
      simpa [ENNReal.toReal_zero, Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_eLp
    simpa using h_toReal.pow 2
  have hG_sq_zero : Tendsto (fun k => ∫ q : ℝ × P2, ‖G_k_lp k q - G_lp q‖ ^ 2 ∂ν_tp2) atTop (𝓝 0) :=
    hnorm_tend (fun k => (hG_k_lp k).sub hG_lp) hG_tendsto
  have hD_sq_zero : Tendsto (fun k => ∫ q : ℝ × P2, ‖D_k_lp k q - D_lp q‖ ^ 2 ∂ν_tp2) atTop (𝓝 0) :=
    hnorm_tend (fun k => (hHs_mem k).sub hH_mem) hdisp_tend
  have hD_k_sq_bdd : ∃ M_D : ℝ, 0 ≤ M_D ∧ ∀ k, Real.sqrt (∫ q : ℝ × P2, ‖D_k_lp k q‖ ^ 2 ∂ν_tp2) ≤ M_D := by
    have h_lim : Tendsto (fun k => Real.sqrt (∫ q : ℝ × P2, ‖D_k_lp k q - D_lp q‖ ^ 2 ∂ν_tp2)) atTop (𝓝 0) := by
      simpa [Real.sqrt_zero, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hD_sq_zero
    obtain ⟨C₀, hC₀, hC₀_bd⟩ := bddAbove_of_tendsto_zero_wc (fun _ => Real.sqrt_nonneg _) h_lim
    let C₁ : ℝ := Real.sqrt (∫ q : ℝ × P2, ‖D_lp q‖ ^ 2 ∂ν_tp2)
    refine ⟨C₀ + C₁, add_nonneg hC₀ (Real.sqrt_nonneg _), fun k => ?_⟩
    exact (sqrt_integral_norm_sq_le_add_wc (hHs_mem k) hH_mem).trans (add_le_add_left (hC₀_bd k) C₁)
  obtain ⟨M_D, hM_D, hD_bd⟩ := hD_k_sq_bdd
  obtain ⟨M_η, hM_η⟩ := isCompact_Icc.bddAbove_image hη_cd.continuous.norm.continuousOn
  let B_η : ℝ := max M_η 0
  have hη_bd : ∀ t ∈ Ioo 0 T, ‖η t‖ ≤ B_η := fun t ht =>
    (hM_η ⟨t, Ioo_subset_Icc_self ht, rfl⟩).trans (le_max_left _ _)
  have h_rew_lim : (∫ t in Ioo 0 T, Ctrl_ext t * η t) =
      ∫ q : ℝ × P2, ⟪G_lp q, D_lp q⟫ * η q.1 ∂ν_tp2 := by
    have h1 : (∫ t in Ioo 0 T, Ctrl_ext t * η t) =
        ∫ t in Ioo 0 T, (∫ w : P2, ⟪G_lp (t, w), D_lp (t, w)⟫) * η t := by
      refine integral_congr_ae ?_
      filter_upwards [h_ae_t_all] with t ht
      rw [ht.2]
    have h_prod : Integrable (fun q : ℝ × P2 => ⟪G_lp q, D_lp q⟫ * η q.1) ν_tp2 := by
      have h_ae_t : ∀ᵐ q : ℝ × P2 ∂ν_tp2, q.1 ∈ Ioo 0 T := by
        change ν_tp2 {q : ℝ × P2 | q.1 ∉ Ioo 0 T} = 0
        have hset : {q : ℝ × P2 | q.1 ∉ Ioo 0 T} = (Ioo 0 T)ᶜ ×ˢ (univ : Set P2) := by ext q; simp
        rw [hset, Measure.prod_prod, Measure.restrict_apply' measurableSet_Ioo, compl_inter_self,
          measure_empty, zero_mul]
      refine (hprod_int.norm.const_mul B_η).mono'
        (hprod_int.aestronglyMeasurable.mul (hη_cd.continuous.comp continuous_fst).aestronglyMeasurable) ?_
      filter_upwards [h_ae_t] with q hqt
      rw [norm_mul, mul_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hη_bd q.1 hqt) (norm_nonneg _)
    rw [h1, integral_prod _ h_prod]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only; exact (integral_mul_const _ _).symm
  have h_rew_k : ∀ k : ℕ, (∫ t in Ioo 0 T, Ctrl_k_ext k t * η t) =
      ∫ q : ℝ × P2, ⟪G_k_lp k q, D_k_lp k q⟫ * η q.1 ∂ν_tp2 := fun k => by
    have h1 : (∫ t in Ioo 0 T, Ctrl_k_ext k t * η t) =
        ∫ t in Ioo 0 T, (∫ w : P2, ⟪G_k_lp k (t, w), D_k_lp k (t, w)⟫) * η t := by
      refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
      dsimp only
      rw [h_ctrlk_eq k t ht]
    have h_prod : Integrable (fun q : ℝ × P2 => ⟪G_k_lp k q, D_k_lp k q⟫ * η q.1) ν_tp2 := by
      have h_ae_t : ∀ᵐ q : ℝ × P2 ∂ν_tp2, q.1 ∈ Ioo 0 T := by
        change ν_tp2 {q : ℝ × P2 | q.1 ∉ Ioo 0 T} = 0
        have hset : {q : ℝ × P2 | q.1 ∉ Ioo 0 T} = (Ioo 0 T)ᶜ ×ˢ (univ : Set P2) := by ext q; simp
        rw [hset, Measure.prod_prod, Measure.restrict_apply' measurableSet_Ioo, compl_inter_self,
          measure_empty, zero_mul]
      refine ((hprod_n_int k).norm.const_mul B_η).mono'
        ((hprod_n_int k).aestronglyMeasurable.mul (hη_cd.continuous.comp continuous_fst).aestronglyMeasurable) ?_
      filter_upwards [h_ae_t] with q hqt
      rw [norm_mul, mul_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hη_bd q.1 hqt) (norm_nonneg _)
    rw [h1, integral_prod _ h_prod]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only; exact (integral_mul_const _ _).symm
  simp_rw [h_rew_k, h_rew_lim]
  have h_bound_err : ∀ k : ℕ,
      ‖(∫ q : ℝ × P2, ⟪G_k_lp k q, D_k_lp k q⟫ * η q.1 ∂ν_tp2) -
          (∫ q : ℝ × P2, ⟪G_lp q, D_lp q⟫ * η q.1 ∂ν_tp2)‖ ≤
        B_η * (Real.sqrt (∫ q : ℝ × P2, ‖G_k_lp k q - G_lp q‖ ^ 2 ∂ν_tp2) * M_D +
          Real.sqrt (∫ q : ℝ × P2, ‖G_lp q‖ ^ 2 ∂ν_tp2) *
            Real.sqrt (∫ q : ℝ × P2, ‖D_k_lp k q - D_lp q‖ ^ 2 ∂ν_tp2)) := fun k => by
    have h_ae_t : ∀ᵐ q : ℝ × P2 ∂ν_tp2, q.1 ∈ Ioo 0 T := by
      change ν_tp2 {q : ℝ × P2 | q.1 ∉ Ioo 0 T} = 0
      have hset : {q : ℝ × P2 | q.1 ∉ Ioo 0 T} = (Ioo 0 T)ᶜ ×ˢ (univ : Set P2) := by ext q; simp
      rw [hset, Measure.prod_prod, Measure.restrict_apply' measurableSet_Ioo, compl_inter_self,
        measure_empty, zero_mul]
    have h_prod1 : Integrable (fun q : ℝ × P2 => ⟪G_k_lp k q, D_k_lp k q⟫ * η q.1) ν_tp2 :=
      ((hprod_n_int k).norm.const_mul B_η).mono'
        ((hprod_n_int k).aestronglyMeasurable.mul (hη_cd.continuous.comp continuous_fst).aestronglyMeasurable)
        (h_ae_t.mono fun q hqt => by
          rw [norm_mul, mul_comm, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hη_bd q.1 hqt) (norm_nonneg _))
    have h_prod2 : Integrable (fun q : ℝ × P2 => ⟪G_lp q, D_lp q⟫ * η q.1) ν_tp2 :=
      (hprod_int.norm.const_mul B_η).mono'
        (hprod_int.aestronglyMeasurable.mul (hη_cd.continuous.comp continuous_fst).aestronglyMeasurable)
        (h_ae_t.mono fun q hqt => by
          rw [norm_mul, mul_comm, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hη_bd q.1 hqt) (norm_nonneg _))
    rw [← integral_sub h_prod1 h_prod2]
    have h_diff_eq : (fun q : ℝ × P2 => ⟪G_k_lp k q, D_k_lp k q⟫ * η q.1 - ⟪G_lp q, D_lp q⟫ * η q.1) =
        fun q => (⟪G_k_lp k q - G_lp q, D_k_lp k q⟫ + ⟪G_lp q, D_k_lp k q - D_lp q⟫) * η q.1 := by
      funext q
      rw [inner_sub_left, inner_sub_right]
      ring
    rw [h_diff_eq]
    have h_rhs_int1 : Integrable (fun q : ℝ × P2 => ‖G_k_lp k q - G_lp q‖ * ‖D_k_lp k q‖) ν_tp2 := by
      have h1 := ((memLp_two_iff_integrable_sq_norm ((hG_k_lp k).sub hG_lp).aestronglyMeasurable).mp ((hG_k_lp k).sub hG_lp))
      have h2 := ((memLp_two_iff_integrable_sq_norm (hHs_mem k).aestronglyMeasurable).mp (hHs_mem k))
      refine ((h1.add h2).div_const 2).mono'
        (((hG_k_lp k).sub hG_lp).aestronglyMeasurable.norm.mul (hHs_mem k).aestronglyMeasurable.norm)
        (Eventually.of_forall fun q => by
          dsimp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          calc ‖G_k_lp k q - G_lp q‖ * ‖D_k_lp k q‖
              = (2 * ‖G_k_lp k q - G_lp q‖ * ‖D_k_lp k q‖) / 2 := by ring
            _ ≤ (‖G_k_lp k q - G_lp q‖ ^ 2 + ‖D_k_lp k q‖ ^ 2) / 2 :=
                div_le_div_of_nonneg_right (two_mul_le_add_sq ‖G_k_lp k q - G_lp q‖ ‖D_k_lp k q‖) zero_le_two)
    have h_rhs_int2 : Integrable (fun q : ℝ × P2 => ‖G_lp q‖ * ‖D_k_lp k q - D_lp q‖) ν_tp2 := by
      have h1 := ((memLp_two_iff_integrable_sq_norm hG_lp.aestronglyMeasurable).mp hG_lp)
      have h2 := ((memLp_two_iff_integrable_sq_norm ((hHs_mem k).sub hH_mem).aestronglyMeasurable).mp ((hHs_mem k).sub hH_mem))
      refine ((h1.add h2).div_const 2).mono'
        (hG_lp.aestronglyMeasurable.norm.mul ((hHs_mem k).sub hH_mem).aestronglyMeasurable.norm)
        (Eventually.of_forall fun q => by
          dsimp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          calc ‖G_lp q‖ * ‖D_k_lp k q - D_lp q‖
              = (2 * ‖G_lp q‖ * ‖D_k_lp k q - D_lp q‖) / 2 := by ring
            _ ≤ (‖G_lp q‖ ^ 2 + ‖D_k_lp k q - D_lp q‖ ^ 2) / 2 :=
                div_le_div_of_nonneg_right (two_mul_le_add_sq ‖G_lp q‖ ‖D_k_lp k q - D_lp q‖) zero_le_two)
    have hcs1 : (∫ q : ℝ × P2, ‖G_k_lp k q - G_lp q‖ * ‖D_k_lp k q‖ ∂ν_tp2) ≤
        Real.sqrt (∫ q : ℝ × P2, ‖G_k_lp k q - G_lp q‖ ^ 2 ∂ν_tp2) * M_D :=
      (integral_norm_mul_le_sqrt_mul_sqrt_wc ((hG_k_lp k).sub hG_lp) (hHs_mem k)).trans
        (mul_le_mul_of_nonneg_left (hD_bd k) (Real.sqrt_nonneg _))
    have hcs2 : (∫ q : ℝ × P2, ‖G_lp q‖ * ‖D_k_lp k q - D_lp q‖ ∂ν_tp2) ≤
        Real.sqrt (∫ q : ℝ × P2, ‖G_lp q‖ ^ 2 ∂ν_tp2) *
          Real.sqrt (∫ q : ℝ × P2, ‖D_k_lp k q - D_lp q‖ ^ 2 ∂ν_tp2) :=
      integral_norm_mul_le_sqrt_mul_sqrt_wc hG_lp ((hHs_mem k).sub hH_mem)
    have h_abs_int : Integrable (fun q : ℝ × P2 =>
        ‖(⟪G_k_lp k q - G_lp q, D_k_lp k q⟫ + ⟪G_lp q, D_k_lp k q - D_lp q⟫) * η q.1‖) ν_tp2 := by
      have heq' : (fun q : ℝ × P2 => (⟪G_k_lp k q - G_lp q, D_k_lp k q⟫ + ⟪G_lp q, D_k_lp k q - D_lp q⟫) * η q.1) =
          fun q => ⟪G_k_lp k q, D_k_lp k q⟫ * η q.1 - ⟪G_lp q, D_lp q⟫ * η q.1 := h_diff_eq.symm
      have heq_norm : (fun q : ℝ × P2 => ‖(⟪G_k_lp k q - G_lp q, D_k_lp k q⟫ + ⟪G_lp q, D_k_lp k q - D_lp q⟫) * η q.1‖) =
          fun q => ‖⟪G_k_lp k q, D_k_lp k q⟫ * η q.1 - ⟪G_lp q, D_lp q⟫ * η q.1‖ :=
        funext fun q => congrArg norm (congrFun heq' q)
      rw [heq_norm]
      exact (h_prod1.sub h_prod2).norm
    have h_ae_bd : ∀ᵐ q : ℝ × P2 ∂ν_tp2,
        ‖(⟪G_k_lp k q - G_lp q, D_k_lp k q⟫ + ⟪G_lp q, D_k_lp k q - D_lp q⟫) * η q.1‖ ≤
          B_η * (‖G_k_lp k q - G_lp q‖ * ‖D_k_lp k q‖ + ‖G_lp q‖ * ‖D_k_lp k q - D_lp q‖) := by
      filter_upwards [h_ae_t] with q hqt
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm _ (|η q.1|)]
      refine mul_le_mul (hη_bd q.1 hqt) ?_ (abs_nonneg _) (by positivity)
      calc |⟪G_k_lp k q - G_lp q, D_k_lp k q⟫ + ⟪G_lp q, D_k_lp k q - D_lp q⟫|
          ≤ |⟪G_k_lp k q - G_lp q, D_k_lp k q⟫| + |⟪G_lp q, D_k_lp k q - D_lp q⟫| := abs_add_le _ _
        _ ≤ ‖G_k_lp k q - G_lp q‖ * ‖D_k_lp k q‖ + ‖G_lp q‖ * ‖D_k_lp k q - D_lp q‖ :=
            add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    calc ‖∫ q : ℝ × P2, (⟪G_k_lp k q - G_lp q, D_k_lp k q⟫ + ⟪G_lp q, D_k_lp k q - D_lp q⟫) * η q.1 ∂ν_tp2‖
        ≤ ∫ q : ℝ × P2, ‖(⟪G_k_lp k q - G_lp q, D_k_lp k q⟫ + ⟪G_lp q, D_k_lp k q - D_lp q⟫) * η q.1‖ ∂ν_tp2 :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ q : ℝ × P2, B_η * (‖G_k_lp k q - G_lp q‖ * ‖D_k_lp k q‖ + ‖G_lp q‖ * ‖D_k_lp k q - D_lp q‖) ∂ν_tp2 :=
          integral_mono_ae h_abs_int ((h_rhs_int1.add h_rhs_int2).const_mul B_η) h_ae_bd
      _ = B_η * ((∫ q : ℝ × P2, ‖G_k_lp k q - G_lp q‖ * ‖D_k_lp k q‖ ∂ν_tp2) +
            (∫ q : ℝ × P2, ‖G_lp q‖ * ‖D_k_lp k q - D_lp q‖ ∂ν_tp2)) := by
          rw [integral_const_mul, integral_add h_rhs_int1 h_rhs_int2]
      _ ≤ B_η * (Real.sqrt (∫ q : ℝ × P2, ‖G_k_lp k q - G_lp q‖ ^ 2 ∂ν_tp2) * M_D +
            Real.sqrt (∫ q : ℝ × P2, ‖G_lp q‖ ^ 2 ∂ν_tp2) *
              Real.sqrt (∫ q : ℝ × P2, ‖D_k_lp k q - D_lp q‖ ^ 2 ∂ν_tp2)) := by
          gcongr
  have hzero : Tendsto (fun k : ℕ => B_η *
      (Real.sqrt (∫ q : ℝ × P2, ‖G_k_lp k q - G_lp q‖ ^ 2 ∂ν_tp2) * M_D +
        Real.sqrt (∫ q : ℝ × P2, ‖G_lp q‖ ^ 2 ∂ν_tp2) *
          Real.sqrt (∫ q : ℝ × P2, ‖D_k_lp k q - D_lp q‖ ^ 2 ∂ν_tp2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => Real.sqrt (∫ q : ℝ × P2, ‖G_k_lp k q - G_lp q‖ ^ 2 ∂ν_tp2)) atTop (𝓝 0) := by
      simpa [Real.sqrt_zero, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hG_sq_zero
    have h2 : Tendsto (fun k => Real.sqrt (∫ q : ℝ × P2, ‖D_k_lp k q - D_lp q‖ ^ 2 ∂ν_tp2)) atTop (𝓝 0) := by
      simpa [Real.sqrt_zero, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hD_sq_zero
    simpa using tendsto_const_nhds.mul ((h1.mul_const _).add (tendsto_const_nhds.mul h2))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero (fun _ => norm_nonneg _) h_bound_err

end WeakComparisonHelpers

section MainTheorem

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P
local notation "Phase" => WithLp 2 P

/-- **Theorem 4.1** (`thm:weak`): finite-action comparison inequality,
closed-time `W₂` continuity, entropy finiteness and chain rule, `C¹`
regularity of `D_σ`, `BV` regularity of `C_σ`, and the distributional
comparison inequality against every spatial comparator `σ ∈ P₂(ℝᵈ)` of
finite entropy relative to `μ_X`. -/
theorem finite_action_comparison
    (T : ℝ) (hT : 0 ≤ T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (K : ℝ)
    (hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v) :
    let μ_X : Measure V := volume.withDensity (fun x : V => ENNReal.ofReal
      (Real.exp (-U x) / (∫ y, Real.exp (-U y))))
    let μ : Measure P := μ_X.prod (stdGaussian V)
    let I : (P → ℝ) → ℝ≥0∞ := fun q =>
      4 * ⨅ (G : P → V)
        (_ : LocallyIntegrableOn (fun z => Real.sqrt (q z)) (⊤ : Opens P) volume ∧
          LocallyIntegrableOn G (⊤ : Opens P) volume ∧
          ∀ (φ : 𝓓((⊤ : Opens P), ℝ)) (v : V),
            (∫ z in (⊤ : Opens P), Real.sqrt (q z) * fderiv ℝ φ z (0, v)) =
              -(∫ z in (⊤ : Opens P), φ z * inner ℝ (G z) v)),
        ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ 2) ∂μ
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
      (_hFisher : (∫⁻ t, I (g (projIcc 0 T hT t))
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
    (let ν_lp : Icc 0 T → ProbabilityMeasure Phase := fun t => (ν t).map (WithLp.toLp 2);
      (∀ t : Icc 0 T, (∫⁻ z : Phase, ‖z‖ₑ ^ (2 : ℝ) ∂(ν_lp t : Measure Phase)) < ⊤) ∧
      (∀ t : Icc 0 T, Tendsto (fun s => wasserstein 2 (ν_lp s) (ν_lp t)) (𝓝 t) (𝓝 0))) ∧
    (∃ G : Z → V, StronglyMeasurable G ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        LocallyIntegrableOn (g (projIcc 0 T hT t)) (⊤ : Opens P) volume ∧
        LocallyIntegrableOn (fun z => G (t, z)) (⊤ : Opens P) volume ∧
        ∀ (φ : 𝓓((⊤ : Opens P), ℝ)) (v : V),
          (∫ z in (⊤ : Opens P), g (projIcc 0 T hT t) z * fderiv ℝ φ z (0, v)) =
            -(∫ z in (⊤ : Opens P), φ z * inner ℝ (G (t, z)) v)) ∧
      let H : ℝ → ℝ := fun t => (klDiv (ν (projIcc 0 T hT t) : Measure P) μ).toReal;
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), Integrable
        (fun z => inner ℝ (W (t, z)) (G (t, z)) / g (projIcc 0 T hT t) z) μ) ∧
        Integrable (fun t => ∫ z,
          ‖inner ℝ (W (t, z)) (G (t, z)) / g (projIcc 0 T hT t) z‖ ∂μ)
          (volume.restrict (Ioo 0 T)) ∧
        IntervalIntegrable (fun t => ∫ z,
          inner ℝ (W (t, z)) (G (t, z)) / g (projIcc 0 T hT t) z ∂μ) volume 0 T ∧
        (∀ t ∈ Icc 0 T, klDiv (ν (projIcc 0 T hT t) : Measure P) μ < ⊤) ∧
        AbsolutelyContinuousOnInterval H 0 T ∧
        ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
          H t - H s = ∫ u in s..t, ∫ z,
            inner ℝ (W (u, z)) (G (u, z)) / g (projIcc 0 T hT u) z ∂μ) ∧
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
        let μ_spatial : C(Icc 0 T, ProbabilityMeasure V) :=
          ⟨fun t => (ν t).map Prod.fst, (ProbabilityMeasure.continuous_map continuous_fst).comp ν.continuous⟩
        let D : Icc 0 T → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 (μ_spatial t) σ).toReal
        let D_ext : ℝ → ℝ := fun t => D (projIcc 0 T hT t)
        let C : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t z.1⟫ ∂(ν t : Measure P)
        let C_ext : ℝ → ℝ := fun t => C (projIcc 0 T hT t)
        let H_tot : Icc 0 T → ℝ := fun t => (klDiv (ν t : Measure P) μ).toReal
        let H_x : Icc 0 T → ℝ := fun t => (klDiv (μ_spatial t : Measure V) μ_X).toReal
        let H_v : Icc 0 T → ℝ := fun t => H_tot t - H_x t
        let H_σ : ℝ := (klDiv (σ : Measure V) μ_X).toReal
        let H_tot_ext : ℝ → ℝ := fun t => H_tot (projIcc 0 T hT t)
        let H_x_ext : ℝ → ℝ := fun t => H_x (projIcc 0 T hT t)
        let H_v_ext : ℝ → ℝ := fun t => H_v (projIcc 0 T hT t)
        let Ctrl_ext : ℝ → ℝ := fun t => ∫ z : P, ⟪W (t, z), z.1 - T_opt (projIcc 0 T hT t) z.1⟫ ∂μ
        Continuous D ∧
        Continuous C ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt D_ext (C_ext t) (Icc 0 T) t) ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt D_ext (C_ext t) t) ∧
        (∀ s t : Icc 0 T, D t - D s = ∫ r in s.1..t.1, C_ext r) ∧
        BoundedVariationOn C_ext (Icc 0 T) ∧
        (∀ t : Icc 0 T, klDiv (ν t : Measure P) μ ≠ ⊤ ∧ klDiv (μ_spatial t : Measure V) μ_X ≠ ⊤) ∧
        (IntegrableOn H_tot_ext (Ioo 0 T) volume ∧ IntegrableOn H_x_ext (Ioo 0 T) volume ∧
          IntegrableOn H_v_ext (Ioo 0 T) volume ∧ IntegrableOn Ctrl_ext (Ioo 0 T) volume) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T),
          Integrable (fun z : P => ⟪W (t, z), z.1 - T_opt (projIcc 0 T hT t) z.1⟫) μ) ∧
        (∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
          (∀ t, 0 ≤ η t) →
          (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t) +
              (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
            ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t ∧
          -(∫ t in Ioo 0 T, C_ext t * deriv η t) +
              (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
            ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t) := by
  intro μ_X μ I hμ2 ν g hg0 hmass hν hinitial2 hinitialEntropy W hW hcontrol hFisher κ f w ρ F Ω J hcontEq
  obtain ⟨c, C₀, hc, _, hE_base⟩ :=
    exists_coercive_quadratic_correction_of_hessian_lower_bound (hU.of_le (by norm_num)) hHessian
  have hE : ∀ z : P, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 := fun z => by
    have h1 := hE_base z.1; linarith
  have hsup := superposition_controlled_paths T hT U hU hZ K hHessian c C₀ hc hE
    hμ2 ν g hg0 hmass hν hinitial2 hinitialEntropy W hW hcontrol hcontEq
  have hν_w2 : (∀ t : Icc 0 T, (∫⁻ z : Phase, ‖z‖ₑ ^ (2 : ℝ) ∂((ν t).map (WithLp.toLp 2) : Measure Phase)) < ⊤) ∧
      (∀ t : Icc 0 T, Tendsto (fun s => wasserstein 2 ((ν s).map (WithLp.toLp 2)) ((ν t).map (WithLp.toLp 2)))
        (𝓝 t) (𝓝 0)) :=
    ⟨hsup.1, hsup.2.1⟩
  have hchain := entropy_chain_rule T hT U hU hZ K hHessian
    hμ2 ν g hg0 hmass hν hinitial2 hinitialEntropy W hW hcontrol hFisher hcontEq
  refine ⟨hν_w2, hchain, fun σ hσ2 hσ_ent => ?_⟩
  let μ_spatial : C(Icc 0 T, ProbabilityMeasure V) :=
    ⟨fun t => (ν t).map Prod.fst, (ProbabilityMeasure.continuous_map continuous_fst).comp ν.continuous⟩
  have hm_toLp : Continuous (WithLp.toLp 2 : P → Phase) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous
  have hsp_mom2 : ∀ t : Icc 0 T, (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) < ⊤ := fun t => by
    have hrew : (((ν t).map (WithLp.toLp 2)).map (fun z : Phase => z.fst) : Measure V) =
        (μ_spatial t : Measure V) := by
      dsimp only [μ_spatial, ContinuousMap.coe_mk]
      rw [ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map,
        Measure.map_map (WithLp.continuous_fst 2 V V).measurable hm_toLp.measurable]
      rfl
    rw [← hrew, ProbabilityMeasure.toMeasure_map,
      lintegral_map (by fun_prop) (WithLp.continuous_fst 2 V V).measurable]
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) (hν_w2.1 t)
    rw [eNorm_two_withLp_prod z]
    exact le_self_add
  have hsp_ac : ∀ t : Icc 0 T, (μ_spatial t : Measure V) ≪ volume := fun t =>
    spatial_marginal_ac_of_density hU hZ (ν t) (g t) (hν t)
  have hex_opt : ∃ T_opt : Icc 0 T → V → V,
      ∀ t : Icc 0 T, Measurable (T_opt t) ∧
        ((ν t).map Prod.fst : Measure V).map (T_opt t) = (σ : Measure V) ∧
        (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure V)) =
          transportCost 2 ((ν t).map Prod.fst) σ := by
    have hex : ∀ t : Icc 0 T, ∃ T_t : V → V, Measurable T_t ∧
        (μ_spatial t : Measure V).map T_t = (σ : Measure V) ∧
        (∫⁻ x : V, edist x (T_t x) ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) =
          transportCost 2 (μ_spatial t) σ := fun t => by
      obtain ⟨T_t, h1, h2, h3, _⟩ := exists_optimal_map_ae_unique (μ_spatial t) σ (hsp_mom2 t) hσ2 (hsp_ac t)
      exact ⟨T_t, h1, h2, h3⟩
    exact ⟨fun t => Classical.choose (hex t), fun t => Classical.choose_spec (hex t)⟩
  refine ⟨hex_opt, fun T_opt hT_meas hT_push hT_opt => ?_⟩
  let D : Icc 0 T → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 (μ_spatial t) σ).toReal
  let D_ext : ℝ → ℝ := fun t => D (projIcc 0 T hT t)
  let C : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t z.1⟫ ∂(ν t : Measure P)
  let C_ext : ℝ → ℝ := fun t => C (projIcc 0 T hT t)
  let H_tot : Icc 0 T → ℝ := fun t => (klDiv (ν t : Measure P) μ).toReal
  let H_x : Icc 0 T → ℝ := fun t => (klDiv (μ_spatial t : Measure V) μ_X).toReal
  let H_v : Icc 0 T → ℝ := fun t => H_tot t - H_x t
  let H_σ : ℝ := (klDiv (σ : Measure V) μ_X).toReal
  let H_tot_ext : ℝ → ℝ := fun t => H_tot (projIcc 0 T hT t)
  let H_x_ext : ℝ → ℝ := fun t => H_x (projIcc 0 T hT t)
  let H_v_ext : ℝ → ℝ := fun t => H_v (projIcc 0 T hT t)
  let Ctrl_ext : ℝ → ℝ := fun t => ∫ z : P, ⟪W (t, z), z.1 - T_opt (projIcc 0 T hT t) z.1⟫ ∂μ
  obtain ⟨G, _, _, _, _, _, hkl_tot_lt, hH_ac, _⟩ := hchain
  have hkl_all : ∀ t : Icc 0 T, klDiv (ν t : Measure P) μ ≠ ⊤ ∧ klDiv (μ_spatial t : Measure V) μ_X ≠ ⊤ := fun t => by
    have h1 : klDiv (ν t : Measure P) μ ≠ ⊤ := by
      have ht := hkl_tot_lt t.1 t.2
      rw [projIcc_of_mem hT t.2] at ht
      exact ht.ne
    have hsp_fst : (μ_spatial t : Measure V) = (ν t : Measure P).fst := by
      change ((ν t).map Prod.fst : Measure V) = _
      rw [ProbabilityMeasure.toMeasure_map]; rfl
    have h2 : klDiv (μ_spatial t : Measure V) μ_X ≠ ⊤ := by
      rw [hsp_fst]
      have : IsProbabilityMeasure (ν t : Measure P) := (ν t).prop
      have : IsProbabilityMeasure μ_X := isProbabilityMeasure_gibbsMeasure hZ
      have : IsProbabilityMeasure (stdGaussian V) := inferInstance
      exact (klDiv_prod_ne_top_iff.mp h1).1
    exact ⟨h1, h2⟩
  rcases hT.eq_or_lt with rfl | hT_pos
  · have : Subsingleton (Icc (0 : ℝ) 0) := by
      rw [Icc_self]; exact inferInstance
    refine ⟨continuous_of_discreteTopology, continuous_of_discreteTopology, fun t ht => ?_, fun t ht => ?_,
      fun s t => ?_, ?_, hkl_all, ?_, ?_, fun η _ _ _ _ => ?_⟩
    · have ht0 : t = 0 := by
        rw [Icc_self] at ht; exact ht
      subst ht0
      dsimp only
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have h_emp : (Icc (0 : ℝ) 0 \ {0} : Set ℝ) = ∅ := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, h2⟩, hx⟩
        exact hx (by linarith)
      rw [h_emp, nhdsWithin_empty]
      exact tendsto_bot
    · exact False.elim (not_lt_of_ge ht.2.le ht.1)
    · rw [Subsingleton.elim t s, sub_self, intervalIntegral.integral_same]
    · have hsub0 : (Icc (0 : ℝ) 0).Subsingleton := fun x hx y hy => by linarith [hx.1, hx.2, hy.1, hy.2]
      exact BoundedVariationOn.of_subsingleton hsub0
    · rw [Ioo_self]; exact ⟨integrableOn_empty, integrableOn_empty, integrableOn_empty, integrableOn_empty⟩
    · rw [Ioo_self, Measure.restrict_empty]; simp
    · rw [Ioo_self]; simp
  -- Positive-horizon branch `0 < T`
  obtain ⟨R_bnd, ν_k, ρ_k, F_k, hk_props, _, hk_w2_sup, hk_wtL1, _, _, _, hk_eLp, _,
      hk_Htot_pt, hk_Hx_pt, hk_Htot_L1, hk_Hx_L1⟩ :=
    compact_recovery T hT_pos.le U hU hZ K hHessian
      hμ2 ν g hg0 hmass hν hinitial2 hinitialEntropy W hW hcontrol hFisher hcontEq
  have hμX_eq : μ_X = gibbsMeasure volume U hZ := rfl
  have hμX2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(gibbsMeasure volume U hZ)) < ⊤ := by
    have hμ_fst : gibbsMeasure volume U hZ = μ.fst := by
      rw [← hμX_eq]
      exact (Measure.fst_prod (μ := μ_X) (ν := stdGaussian V)).symm
    rw [hμ_fst, Measure.fst, lintegral_map (by fun_prop) measurable_fst]
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hμ2
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
  have hk_comp : ∀ k : ℕ, ∃ T_k : Icc 0 T → V → V,
      (∀ t : Icc 0 T, Measurable (T_k t) ∧
        ((ν_k k t).map Prod.fst : Measure V).map (T_k t) = (σ : Measure V) ∧
        (∫⁻ x : V, edist x (T_k t x) ^ (2 : ℝ) ∂((ν_k k t).map Prod.fst : Measure V)) =
          transportCost 2 ((ν_k k t).map Prod.fst) σ) ∧
      (let μ_sp_k : C(Icc 0 T, ProbabilityMeasure V) :=
        ⟨fun t => (ν_k k t).map Prod.fst, (ProbabilityMeasure.continuous_map continuous_fst).comp (ν_k k).continuous⟩
      let D_k : Icc 0 T → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 (μ_sp_k t) σ).toReal
      let D_k_ext : ℝ → ℝ := fun t => D_k (projIcc 0 T hT_pos.le t)
      let C_k : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_k t z.1⟫ ∂(ν_k k t : Measure P)
      let C_k_ext : ℝ → ℝ := fun t => C_k (projIcc 0 T hT_pos.le t)
      let H_tot_k : Icc 0 T → ℝ := fun t => (klDiv (ν_k k t : Measure P) μ).toReal
      let H_x_k : Icc 0 T → ℝ := fun t => (klDiv (μ_sp_k t : Measure V) μ_X).toReal
      let H_v_k : Icc 0 T → ℝ := fun t => H_tot_k t - H_x_k t
      let Ctrl_k : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪F_k k (t.1, z), z.1 - T_k t z.1⟫
      let H_tot_k_ext : ℝ → ℝ := fun t => H_tot_k (projIcc 0 T hT_pos.le t)
      let H_v_k_ext : ℝ → ℝ := fun t => H_v_k (projIcc 0 T hT_pos.le t)
      let Ctrl_k_ext : ℝ → ℝ := fun t => Ctrl_k (projIcc 0 T hT_pos.le t)
      Continuous D_k ∧ Continuous C_k ∧ (∀ t ∈ Ioo 0 T, HasDerivAt D_k_ext (C_k_ext t) t) ∧
      (∀ s t : Icc 0 T, D_k t - D_k s = ∫ r in s.1..t.1, C_k_ext r) ∧
      (∀ t : Icc 0 T, klDiv (ν_k k t : Measure P) μ ≠ ⊤ ∧ klDiv (μ_sp_k t : Measure V) μ_X ≠ ⊤) ∧
      Continuous H_tot_k ∧ Continuous H_x_k ∧ Continuous H_v_k ∧
      IntegrableOn Ctrl_k_ext (Ioo 0 T) volume ∧
      (∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T → (∀ t, 0 ≤ η t) →
        (∫ t in Ioo 0 T, D_k_ext t * deriv (deriv η) t) +
            (∫ t in Ioo 0 T, (H_tot_k_ext t - H_σ + K * D_k_ext t) * η t) ≤
          ∫ t in Ioo 0 T, (3 * H_v_k_ext t + Ctrl_k_ext t) * η t ∧
        -(∫ t in Ioo 0 T, C_k_ext t * deriv η t) +
            (∫ t in Ioo 0 T, (H_tot_k_ext t - H_σ + K * D_k_ext t) * η t) ≤
          ∫ t in Ioo 0 T, (3 * H_v_k_ext t + Ctrl_k_ext t) * η t)) := fun k => by
    have hp := hk_props k
    exact exists_optimal_map_compact_comparison hT_pos hU hZ hμX2 hHessian
      hp.2.1 hp.2.2.2.1 hp.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1
      hp.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.1
      hσ2 hσ_ent (ν_k k) hp.2.2.2.2.2.2.2.1
  let T_opt_k : ℕ → Icc 0 T → V → V := fun k => Classical.choose (hk_comp k)
  have hk_spec : ∀ k : ℕ, _ := fun k => Classical.choose_spec (hk_comp k)
  let μ_sp_k : ℕ → C(Icc 0 T, ProbabilityMeasure V) := fun k =>
    ⟨fun t => (ν_k k t).map Prod.fst, (ProbabilityMeasure.continuous_map continuous_fst).comp (ν_k k).continuous⟩
  let D_k : ℕ → Icc 0 T → ℝ := fun k t => (1 / 2 : ℝ) * (transportCost 2 (μ_sp_k k t) σ).toReal
  let D_k_ext : ℕ → ℝ → ℝ := fun k t => D_k k (projIcc 0 T hT_pos.le t)
  let C_k : ℕ → Icc 0 T → ℝ := fun k t => ∫ z : P, ⟪z.2, z.1 - T_opt_k k t z.1⟫ ∂(ν_k k t : Measure P)
  let C_k_ext : ℕ → ℝ → ℝ := fun k t => C_k k (projIcc 0 T hT_pos.le t)
  let H_tot_k : ℕ → Icc 0 T → ℝ := fun k t => (klDiv (ν_k k t : Measure P) μ).toReal
  let H_x_k : ℕ → Icc 0 T → ℝ := fun k t => (klDiv (μ_sp_k k t : Measure V) μ_X).toReal
  let H_v_k : ℕ → Icc 0 T → ℝ := fun k t => H_tot_k k t - H_x_k k t
  let Ctrl_k : ℕ → Icc 0 T → ℝ := fun k t => ∫ z : P, ⟪F_k k (t.1, z), z.1 - T_opt_k k t z.1⟫
  let H_tot_k_ext : ℕ → ℝ → ℝ := fun k t => H_tot_k k (projIcc 0 T hT_pos.le t)
  let H_v_k_ext : ℕ → ℝ → ℝ := fun k t => H_v_k k (projIcc 0 T hT_pos.le t)
  let Ctrl_k_ext : ℕ → ℝ → ℝ := fun k t => Ctrl_k k (projIcc 0 T hT_pos.le t)
  let ν_lp : Icc 0 T → ProbabilityMeasure Phase := fun t => (ν t).map (WithLp.toLp 2)
  let ν_k_lp : ℕ → Icc 0 T → ProbabilityMeasure Phase := fun k t => (ν_k k t).map (WithLp.toLp 2)
  obtain ⟨C_mom, hC_mom_fin, hν_mom_bd, hνk_mom_bd⟩ :=
    eventually_bounded_second_moments_of_uniform_wasserstein ν_k_lp ν_lp hν_w2.1 hν_w2.2 hk_w2_sup
  have hνk2 : ∀ k (t : Icc 0 T), (∫⁻ w : Phase, ‖w‖ₑ ^ (2 : ℝ) ∂(ν_k_lp k t : Measure Phase)) < ⊤ := fun k t => by
    let R₀ := max (R_bnd k) 0
    have hνk_null : (ν_k k t : Measure P) (closedBall (0 : P) R₀)ᶜ = 0 :=
      measure_mono_null (show (closedBall (0 : P) R₀)ᶜ ⊆ (closedBall (0 : P) (R_bnd k))ᶜ from
          fun z hz h => hz (closedBall_subset_closedBall (le_max_left _ _) h))
        ((hk_props k).2.2.2.2.2.2.2.2.1 t)
    rw [ProbabilityMeasure.toMeasure_map,
      lintegral_map (by fun_prop) hm_toLp.measurable]
    have h_ae : ∀ᵐ z ∂(ν_k k t : Measure P), z ∈ closedBall (0 : P) R₀ := by
      rw [← compl_compl (closedBall (0 : P) R₀)]; exact compl_mem_ae_iff.mpr hνk_null
    calc (∫⁻ z : P, ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) ∂(ν_k k t : Measure P))
        ≤ ∫⁻ _ : P, ENNReal.ofReal (2 * R₀ ^ 2) ∂(ν_k k t : Measure P) := by
          refine lintegral_mono_ae (h_ae.mono fun z hz => ?_)
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 z)]
          have h1 : ‖z.1‖ ≤ R₀ := (norm_fst_le z).trans (mem_closedBall_zero_iff.mp hz)
          have h2 : ‖z.2‖ ≤ R₀ := (norm_snd_le z).trans (mem_closedBall_zero_iff.mp hz)
          calc ‖(WithLp.toLp 2 z).fst‖ ^ 2 + ‖(WithLp.toLp 2 z).snd‖ ^ 2
              ≤ R₀ ^ 2 + R₀ ^ 2 := add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)
            _ = 2 * R₀ ^ 2 := by ring
      _ = ENNReal.ofReal (2 * R₀ ^ 2) := by
          have : IsProbabilityMeasure (ν_k k t : Measure P) := (ν_k k t).prop
          rw [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
  -- Common `‖·‖²` helper on `Phase`
  have h_lip_fst : LipschitzWith 1 (fun z : Phase => z.fst) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm]
      have hsq : ‖(x - y).fst‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2 (x - y)]; exact le_add_of_nonneg_right (sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hν_lp_fst : ∀ t : Icc 0 T, (ν_lp t).map (fun z : Phase => z.fst) = μ_spatial t := fun t => by
    refine ProbabilityMeasure.toMeasure_injective ?_
    dsimp only [ν_lp, μ_spatial, ContinuousMap.coe_mk]
    rw [ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,
      Measure.map_map (WithLp.continuous_fst 2 V V).measurable hm_toLp.measurable]
    rfl
  have hνk_lp_fst : ∀ k (t : Icc 0 T), (ν_k_lp k t).map (fun z : Phase => z.fst) = μ_sp_k k t := fun k t => by
    refine ProbabilityMeasure.toMeasure_injective ?_
    dsimp only [ν_k_lp, μ_sp_k, ContinuousMap.coe_mk]
    rw [ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,
      Measure.map_map (WithLp.continuous_fst 2 V V).measurable hm_toLp.measurable]
    rfl
  -- Finite transportCost bound on `(μ_spatial t, σ)` and `(μ_sp_k k t, σ)`
  have h_cost_fin : ∀ t : Icc 0 T, transportCost 2 (μ_spatial t) σ < ⊤ := fun t => by
    let π_tr := (μ_spatial t).prod σ
    have h_cpl : IsCoupling (μ_spatial t) σ π_tr := ⟨Measure.fst_prod.symm, Measure.snd_prod.symm⟩
    refine lt_of_le_of_lt (transportCost_le_of_isCoupling (p := 2) h_cpl) ?_
    change ∫⁻ q : V × V, edist q.1 q.2 ^ (2 : ℝ) ∂((μ_spatial t : Measure V).prod (σ : Measure V)) < ⊤
    have hm_en2 : Measurable (fun x : V => ‖x‖ₑ ^ (2 : ℝ)) := continuous_eNorm.measurable.pow_const 2
    have hm_pair : Measurable (fun q : V × V => ‖q.1‖ₑ ^ (2 : ℝ) + ‖q.2‖ₑ ^ (2 : ℝ)) :=
      (hm_en2.comp measurable_fst).add (hm_en2.comp measurable_snd)
    refine lt_of_le_of_lt (lintegral_mono (g := fun q : V × V => 2 * (‖q.1‖ₑ ^ (2 : ℝ) + ‖q.2‖ₑ ^ (2 : ℝ))) fun q => by
      have h0 : edist q.1 q.2 ≤ ‖q.1‖ₑ + ‖q.2‖ₑ := by
        calc edist q.1 q.2 ≤ edist q.1 0 + edist 0 q.2 := edist_triangle _ 0 _
          _ = ‖q.1‖ₑ + ‖q.2‖ₑ := by rw [edist_zero_right, edist_zero_left]; rfl
      refine (ENNReal.rpow_le_rpow h0 (by positivity)).trans ?_
      calc (‖q.1‖ₑ + ‖q.2‖ₑ) ^ (2 : ℝ)
          = ENNReal.ofReal ((‖q.1‖ + ‖q.2‖) ^ 2) := by
              rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
                ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)]
        _ ≤ ENNReal.ofReal (2 * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) :=
              ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖q.1‖ - ‖q.2‖)])
        _ = 2 * (‖q.1‖ₑ ^ (2 : ℝ) + ‖q.2‖ₑ ^ (2 : ℝ)) := by
              rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
                ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
                ofReal_norm, ofReal_norm, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ENNReal.ofReal_ofNat]) ?_
    rw [lintegral_const_mul _ hm_pair, lintegral_prod _ hm_pair.aemeasurable]
    have : IsProbabilityMeasure (μ_spatial t : Measure V) := (μ_spatial t).prop
    have : IsProbabilityMeasure (σ : Measure V) := σ.prop
    simp_rw [lintegral_add_right _ hm_en2, lintegral_const, measure_univ, mul_one]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hsp_mom2 t, hσ2⟩)
  -- `Continuous D`, pointwise `D_k → D`, eventual uniform bound on `D_k`
  have hD_cont : Continuous D := by
    rw [continuous_iff_continuousAt]
    intro t
    have hw_sp : Tendsto (fun s => wasserstein 2 (μ_spatial s) (μ_spatial t)) (𝓝 t) (𝓝 0) := by
      have hle : ∀ s : Icc 0 T, wasserstein 2 (μ_spatial s) (μ_spatial t) ≤ wasserstein 2 (ν_lp s) (ν_lp t) := fun s => by
        rw [← hν_lp_fst s, ← hν_lp_fst t]
        exact (wasserstein_two_map_le h_lip_fst (ν_lp s) (ν_lp t)).trans_eq (by simp)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hν_w2.2 t) (fun _ => bot_le) hle
    have hcost_t := (ENNReal.tendsto_toReal (h_cost_fin t).ne).comp (tendsto_transportCost_two_fixed_right hw_sp σ)
    exact tendsto_const_nhds.mul hcost_t
  have hDk_tend : ∀ t : Icc 0 T, Tendsto (fun k => D_k k t) atTop (𝓝 (D t)) := fun t => by
    have hw_fst : Tendsto (fun k => wasserstein 2 (μ_sp_k k t) (μ_spatial t)) atTop (𝓝 0) := by
      have h_le : ∀ k, wasserstein 2 (μ_sp_k k t) (μ_spatial t) ≤ wasserstein 2 (ν_k_lp k t) (ν_lp t) := fun k => by
        rw [← hνk_lp_fst k t, ← hν_lp_fst t]
        exact (wasserstein_two_map_le h_lip_fst (ν_k_lp k t) (ν_lp t)).trans_eq (by simp)
      have hw_lp : Tendsto (fun k => wasserstein 2 (ν_k_lp k t) (ν_lp t)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hk_w2_sup (fun _ => bot_le)
          fun k => le_iSup (fun s : Icc 0 T => wasserstein 2 (ν_k_lp k s) (ν_lp s)) t
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw_lp (fun _ => bot_le) h_le
    exact tendsto_const_nhds.mul ((ENNReal.tendsto_toReal (h_cost_fin t).ne).comp
      (tendsto_transportCost_two_fixed_right hw_fst σ))
  have hD_ev_bd : ∃ B_D : ℝ, 0 ≤ B_D ∧ ∀ᶠ k in atTop, ∀ t : Icc 0 T, |D_k k t| ≤ B_D := by
    let B_D := (C_mom.toReal + (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)).toReal)
    refine ⟨B_D, add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [hνk_mom_bd] with k hk_bd
    intro t
    rw [abs_of_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg)]
    have hcost_le : (transportCost 2 (μ_sp_k k t) σ).toReal ≤ 2 * B_D := by
      let π_tr := (μ_sp_k k t).prod σ
      have h_cpl : IsCoupling (μ_sp_k k t) σ π_tr := ⟨Measure.fst_prod.symm, Measure.snd_prod.symm⟩
      have hle := transportCost_le_of_isCoupling (p := 2) h_cpl
      have hm_en2 : Measurable (fun x : V => ‖x‖ₑ ^ (2 : ℝ)) := continuous_eNorm.measurable.pow_const 2
      have hm_pair : Measurable (fun q : V × V => ‖q.1‖ₑ ^ (2 : ℝ) + ‖q.2‖ₑ ^ (2 : ℝ)) :=
        (hm_en2.comp measurable_fst).add (hm_en2.comp measurable_snd)
      have h_int_le : transportCost 2 (μ_sp_k k t) σ ≤ 2 * (C_mom + ∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) := by
        refine hle.trans (le_trans (lintegral_mono (g := fun q : V × V => 2 * (‖q.1‖ₑ ^ (2 : ℝ) + ‖q.2‖ₑ ^ (2 : ℝ))) fun q => ?_) ?_)
        · have h0 : edist q.1 q.2 ≤ ‖q.1‖ₑ + ‖q.2‖ₑ := by
            calc edist q.1 q.2 ≤ edist q.1 0 + edist 0 q.2 := edist_triangle _ 0 _
              _ = ‖q.1‖ₑ + ‖q.2‖ₑ := by rw [edist_zero_right, edist_zero_left]; rfl
          refine (ENNReal.rpow_le_rpow h0 (by positivity)).trans ?_
          calc (‖q.1‖ₑ + ‖q.2‖ₑ) ^ (2 : ℝ)
              = ENNReal.ofReal ((‖q.1‖ + ‖q.2‖) ^ 2) := by
                  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
                    ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)]
            _ ≤ ENNReal.ofReal (2 * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) :=
                  ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖q.1‖ - ‖q.2‖)])
            _ = 2 * (‖q.1‖ₑ ^ (2 : ℝ) + ‖q.2‖ₑ ^ (2 : ℝ)) := by
                  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
                    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
                    ofReal_norm, ofReal_norm, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ENNReal.ofReal_ofNat]
        · dsimp only [π_tr]
          rw [ProbabilityMeasure.toMeasure_prod, lintegral_const_mul _ hm_pair, lintegral_prod _ hm_pair.aemeasurable]
          have : IsProbabilityMeasure (μ_sp_k k t : Measure V) := (μ_sp_k k t).prop
          have : IsProbabilityMeasure (σ : Measure V) := σ.prop
          simp_rw [lintegral_add_right _ hm_en2, lintegral_const, measure_univ, mul_one]
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) zero_le_two
          rw [← hνk_lp_fst k t, ProbabilityMeasure.toMeasure_map,
            lintegral_map (by fun_prop) (WithLp.continuous_fst 2 V V).measurable]
          refine (lintegral_mono fun z => ?_).trans (hk_bd t)
          rw [eNorm_two_withLp_prod z]; exact le_self_add
      have hne1 : 2 * (C_mom + ∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) ≠ ⊤ :=
        (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hC_mom_fin, hσ2⟩)).ne
      calc (transportCost 2 (μ_sp_k k t) σ).toReal
          ≤ (2 * (C_mom + ∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V))).toReal := ENNReal.toReal_mono hne1 h_int_le
        _ = 2 * B_D := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_add hC_mom_fin.ne hσ2.ne]
    change (1 / 2 : ℝ) * (transportCost 2 (μ_sp_k k t) σ).toReal ≤ B_D; linarith
  -- `Continuous C`, pointwise `C_k → C`, eventual uniform bound on `C_k`
  have hC_cont : Continuous C := by
    rw [continuous_iff_seqContinuous]
    intro tn t htn
    have hw_s : Tendsto (fun n => wasserstein 2 (ν_lp (tn n)) (ν_lp t)) atTop (𝓝 0) :=
      (hν_w2.2 t).comp htn
    have h_ac_lp : ∀ s : Icc 0 T, ((ν_lp s).map (fun z : Phase => z.fst) : Measure V) ≪ volume := fun s => by
      rw [hν_lp_fst s]; exact hsp_ac s
    have hT_lp_opt : ∀ s : Icc 0 T,
        ((ν_lp s).map (fun z : Phase => z.fst) : Measure V).map (T_opt s) = (σ : Measure V) ∧
        (∫⁻ x : V, edist x (T_opt s x) ^ (2 : ℝ) ∂((ν_lp s).map (fun z : Phase => z.fst) : Measure V)) =
          transportCost 2 ((ν_lp s).map (fun z : Phase => z.fst)) σ := fun s => by
      rw [hν_lp_fst s]; exact ⟨hT_push s, hT_opt s⟩
    have hst := (transport_stability σ hσ2).1 (fun n => ν_lp (tn n)) (ν_lp t)
      (fun n => hν_w2.1 (tn n)) (hν_w2.1 t) (fun n => h_ac_lp (tn n)) (h_ac_lp t) hw_s
    have h_rew_C : ∀ s : Icc 0 T, C s = ∫ z : Phase, ⟪z.snd, z.fst - T_opt s z.fst⟫ ∂(ν_lp s : Measure Phase) := fun s => by
      dsimp only [C, ν_lp]
      have hm_in : Measurable (fun z : Phase => ⟪z.snd, z.fst - T_opt s z.fst⟫) :=
        continuous_inner.measurable.comp ((WithLp.continuous_snd 2 V V).measurable.prodMk
          ((WithLp.continuous_fst 2 V V).measurable.sub ((hT_meas s).comp (WithLp.continuous_fst 2 V V).measurable)))
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map hm_toLp.measurable.aemeasurable hm_in.aestronglyMeasurable]
      rfl
    obtain ⟨Ts, T₀, _, _, hTs_opt, hT₀_opt, h_all⟩ := hst
    have h_res := h_all (fun n => T_opt (tn n)) (T_opt t)
      (fun n => hT_meas (tn n)) (hT_meas t) (fun n => hT_lp_opt (tn n)) (hT_lp_opt t)
    simpa only [Function.comp_def, ← h_rew_C] using h_res.2.2.2
  have hCk_tend : ∀ t : Icc 0 T, Tendsto (fun k => C_k k t) atTop (𝓝 (C t)) := by
    intro t
    have hw_t : Tendsto (fun k => wasserstein 2 (ν_k_lp k t) (ν_lp t)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hk_w2_sup (fun _ => bot_le)
        fun k => le_iSup (fun s : Icc 0 T => wasserstein 2 (ν_k_lp k s) (ν_lp s)) t
    have h_ac_lp : ((ν_lp t).map (fun z : Phase => z.fst) : Measure V) ≪ volume := by
      rw [hν_lp_fst t]; exact hsp_ac t
    have hk_ac_lp : ∀ k, ((ν_k_lp k t).map (fun z : Phase => z.fst) : Measure V) ≪ volume := fun k => by
      rw [hνk_lp_fst k t]
      have h1 : ((ν_k_lp k t).map (fun z : Phase => z.fst) : Measure V) ≪ volume := by
        refine spatial_marginal_absolutelyContinuous_of_phase (ν_k_lp k t) ?_
        dsimp only [ν_k_lp]
        have hm_ρt : Measurable (fun z : P => ρ_k k (t.1, z)) :=
          (hk_props k).2.1.continuous.comp (continuous_const.prodMk continuous_id) |>.measurable
        rw [ProbabilityMeasure.toMeasure_map, (hk_props k).2.2.2.2.2.2.2.1 t,
          map_toLp_withDensity_eq_wc (fun z => ρ_k k (t.1, z)) hm_ρt]
        exact withDensity_absolutelyContinuous _ _
      rwa [hνk_lp_fst k t] at h1
    have hTk_lp_opt : ∀ k,
        ((ν_k_lp k t).map (fun z : Phase => z.fst) : Measure V).map (T_opt_k k t) = (σ : Measure V) ∧
        (∫⁻ x : V, edist x (T_opt_k k t x) ^ (2 : ℝ) ∂((ν_k_lp k t).map (fun z : Phase => z.fst) : Measure V)) =
          transportCost 2 ((ν_k_lp k t).map (fun z : Phase => z.fst)) σ := fun k => by
      rw [hνk_lp_fst k t]; exact ⟨((hk_spec k).1 t).2.1, ((hk_spec k).1 t).2.2⟩
    have hT_lp_opt :
        ((ν_lp t).map (fun z : Phase => z.fst) : Measure V).map (T_opt t) = (σ : Measure V) ∧
        (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν_lp t).map (fun z : Phase => z.fst) : Measure V)) =
          transportCost 2 ((ν_lp t).map (fun z : Phase => z.fst)) σ := by
      rw [hν_lp_fst t]; exact ⟨hT_push t, hT_opt t⟩
    obtain ⟨_, _, _, _, _, _, h_all⟩ := (transport_stability σ hσ2).1 (fun k => ν_k_lp k t) (ν_lp t)
      (fun k => hνk2 k t) (hν_w2.1 t) hk_ac_lp h_ac_lp hw_t
    have h_res := h_all (fun k => T_opt_k k t) (T_opt t)
      (fun k => ((hk_spec k).1 t).1) (hT_meas t) hTk_lp_opt hT_lp_opt
    have h_rew_Ck : ∀ k, C_k k t = ∫ z : Phase, ⟪z.snd, z.fst - T_opt_k k t z.fst⟫ ∂(ν_k_lp k t : Measure Phase) := fun k => by
      dsimp only [C_k, ν_k_lp]
      have hm_in : Measurable (fun z : Phase => ⟪z.snd, z.fst - T_opt_k k t z.fst⟫) :=
        continuous_inner.measurable.comp ((WithLp.continuous_snd 2 V V).measurable.prodMk
          ((WithLp.continuous_fst 2 V V).measurable.sub ((((hk_spec k).1 t).1).comp (WithLp.continuous_fst 2 V V).measurable)))
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map hm_toLp.measurable.aemeasurable hm_in.aestronglyMeasurable]
      rfl
    have h_rew_C : C t = ∫ z : Phase, ⟪z.snd, z.fst - T_opt t z.fst⟫ ∂(ν_lp t : Measure Phase) := by
      dsimp only [C, ν_lp]
      have hm_in : Measurable (fun z : Phase => ⟪z.snd, z.fst - T_opt t z.fst⟫) :=
        continuous_inner.measurable.comp ((WithLp.continuous_snd 2 V V).measurable.prodMk
          ((WithLp.continuous_fst 2 V V).measurable.sub ((hT_meas t).comp (WithLp.continuous_fst 2 V V).measurable)))
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map hm_toLp.measurable.aemeasurable hm_in.aestronglyMeasurable]
      rfl
    simpa only [← h_rew_Ck, ← h_rew_C] using h_res.2.2.2
  have hC_ev_bd : ∃ B_C : ℝ, 0 ≤ B_C ∧ ∀ᶠ k in atTop, ∀ t : Icc 0 T, |C_k k t| ≤ B_C := by
    let B_C := 2 * C_mom.toReal + (∫ y : V, ‖y‖ ^ 2 ∂(σ : Measure V))
    refine ⟨B_C, add_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg) (integral_nonneg fun _ => sq_nonneg _), ?_⟩
    filter_upwards [hνk_mom_bd] with k hk_bd t
    have hm_in : Measurable (fun z : Phase => ⟪z.snd, z.fst - T_opt_k k t z.fst⟫) :=
      continuous_inner.measurable.comp ((WithLp.continuous_snd 2 V V).measurable.prodMk
        ((WithLp.continuous_fst 2 V V).measurable.sub ((((hk_spec k).1 t).1).comp (WithLp.continuous_fst 2 V V).measurable)))
    have h_rew_Ck : C_k k t = ∫ z : Phase, ⟪z.snd, z.fst - T_opt_k k t z.fst⟫ ∂(ν_k_lp k t : Measure Phase) := by
      dsimp only [C_k, ν_k_lp]
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map hm_toLp.measurable.aemeasurable hm_in.aestronglyMeasurable]
      rfl
    rw [h_rew_Ck]
    have hmom_z2 : Integrable (fun z : Phase => ‖z‖ ^ 2) (ν_k_lp k t : Measure Phase) := by
      refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
      change (∫⁻ z : Phase, ‖‖z‖ ^ 2‖ₑ ∂(ν_k_lp k t : Measure Phase)) < ⊤
      refine lt_of_le_of_lt (lintegral_mono fun z => ?_) (hνk2 k t)
      rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_two]
    have hT2_z : Integrable (fun z : Phase => ‖T_opt_k k t z.fst‖ ^ 2) (ν_k_lp k t : Measure Phase) := by
      have hσ_sq : Integrable (fun y : V => ‖y‖ ^ 2) (σ : Measure V) := by
        refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
        change (∫⁻ y : V, ‖‖y‖ ^ 2‖ₑ ∂(σ : Measure V)) < ⊤
        refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hσ2
        rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_two]
      have hT2_sp : Integrable (fun x : V => ‖T_opt_k k t x‖ ^ 2) (μ_sp_k k t : Measure V) := by
        have h_push : ((μ_sp_k k t : Measure V).map (T_opt_k k t)) = (σ : Measure V) := ((hk_spec k).1 t).2.1
        exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : V => ‖x‖ ^ 2) _)
          ((hk_spec k).1 t).1.aemeasurable).mp (by rw [h_push]; exact hσ_sq)
      rw [← hνk_lp_fst k t, ProbabilityMeasure.toMeasure_map] at hT2_sp
      exact (integrable_map_measure ((((hk_spec k).1 t).1.norm.pow_const 2).aestronglyMeasurable)
        (WithLp.continuous_fst 2 V V).measurable.aemeasurable).mp hT2_sp
    have h_dom_int : Integrable (fun z : Phase => 2 * ‖z‖ ^ 2 + ‖T_opt_k k t z.fst‖ ^ 2) (ν_k_lp k t : Measure Phase) :=
      (hmom_z2.const_mul 2).add hT2_z
    have h_in_int : Integrable (fun z : Phase => ‖⟪z.snd, z.fst - T_opt_k k t z.fst⟫‖) (ν_k_lp k t : Measure Phase) := by
      refine h_dom_int.mono' hm_in.norm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, WithLp.prod_norm_sq_eq_of_L2 z]
      have h1 : |⟪z.snd, z.fst - T_opt_k k t z.fst⟫| ≤ ‖z.snd‖ * ‖z.fst - T_opt_k k t z.fst‖ :=
        abs_real_inner_le_norm _ _
      have h2 : ‖z.fst - T_opt_k k t z.fst‖ ≤ ‖z.fst‖ + ‖T_opt_k k t z.fst‖ := norm_sub_le _ _
      have h2m : ‖z.snd‖ * ‖z.fst - T_opt_k k t z.fst‖ ≤ ‖z.snd‖ * (‖z.fst‖ + ‖T_opt_k k t z.fst‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg z.snd)
      have h3 : ‖z.snd‖ * (‖z.fst‖ + ‖T_opt_k k t z.fst‖) = ‖z.snd‖ * ‖z.fst‖ + ‖z.snd‖ * ‖T_opt_k k t z.fst‖ := by ring
      nlinarith [sq_nonneg (‖z.snd‖ - ‖z.fst‖), sq_nonneg (‖z.snd‖ - ‖T_opt_k k t z.fst‖)]
    have h_abs_le : |∫ z : Phase, ⟪z.snd, z.fst - T_opt_k k t z.fst⟫ ∂(ν_k_lp k t : Measure Phase)| ≤
        ∫ z : Phase, (2 * ‖z‖ ^ 2 + ‖T_opt_k k t z.fst‖ ^ 2) ∂(ν_k_lp k t : Measure Phase) := by
      calc |∫ z : Phase, ⟪z.snd, z.fst - T_opt_k k t z.fst⟫ ∂(ν_k_lp k t : Measure Phase)|
          = ‖∫ z : Phase, ⟪z.snd, z.fst - T_opt_k k t z.fst⟫ ∂(ν_k_lp k t : Measure Phase)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ z : Phase, ‖⟪z.snd, z.fst - T_opt_k k t z.fst⟫‖ ∂(ν_k_lp k t : Measure Phase) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ z : Phase, (2 * ‖z‖ ^ 2 + ‖T_opt_k k t z.fst‖ ^ 2) ∂(ν_k_lp k t : Measure Phase) :=
            integral_mono h_in_int h_dom_int fun z => by
              rw [Real.norm_eq_abs, WithLp.prod_norm_sq_eq_of_L2 z]
              have h1 := abs_real_inner_le_norm z.snd (z.fst - T_opt_k k t z.fst)
              have h2 := norm_sub_le z.fst (T_opt_k k t z.fst)
              have h2m : ‖z.snd‖ * ‖z.fst - T_opt_k k t z.fst‖ ≤ ‖z.snd‖ * (‖z.fst‖ + ‖T_opt_k k t z.fst‖) :=
                mul_le_mul_of_nonneg_left h2 (norm_nonneg z.snd)
              have h3 : ‖z.snd‖ * (‖z.fst‖ + ‖T_opt_k k t z.fst‖) =
                  ‖z.snd‖ * ‖z.fst‖ + ‖z.snd‖ * ‖T_opt_k k t z.fst‖ := by ring
              nlinarith [sq_nonneg (‖z.snd‖ - ‖z.fst‖), sq_nonneg (‖z.snd‖ - ‖T_opt_k k t z.fst‖)]
    refine h_abs_le.trans ?_
    rw [integral_add (hmom_z2.const_mul 2) hT2_z, integral_const_mul]
    have h_z_bd : (∫ z : Phase, ‖z‖ ^ 2 ∂(ν_k_lp k t : Measure Phase)) ≤ C_mom.toReal := by
      have h_ofR : ENNReal.ofReal (∫ z : Phase, ‖z‖ ^ 2 ∂(ν_k_lp k t : Measure Phase)) ≤ C_mom := by
        rw [ofReal_integral_eq_lintegral_ofReal hmom_z2 (Eventually.of_forall fun _ => sq_nonneg _)]
        refine (lintegral_mono fun z => ?_).trans (hk_bd t)
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact (ENNReal.ofReal_le_iff_le_toReal hC_mom_fin.ne).mp h_ofR
    have h_T_eq : (∫ z : Phase, ‖T_opt_k k t z.fst‖ ^ 2 ∂(ν_k_lp k t : Measure Phase)) =
        ∫ y : V, ‖y‖ ^ 2 ∂(σ : Measure V) := by
      have hm_T_sq : Measurable (fun x : V => ‖T_opt_k k t x‖ ^ 2) :=
        (((hk_spec k).1 t).1.norm.pow_const 2)
      have h1 : (∫ z : Phase, ‖T_opt_k k t z.fst‖ ^ 2 ∂(ν_k_lp k t : Measure Phase)) =
          ∫ x : V, ‖T_opt_k k t x‖ ^ 2 ∂(μ_sp_k k t : Measure V) := by
        rw [← hνk_lp_fst k t, ProbabilityMeasure.toMeasure_map]
        exact (integral_map (WithLp.continuous_fst 2 V V).measurable.aemeasurable
          hm_T_sq.aestronglyMeasurable).symm
      have h_push : ((μ_sp_k k t : Measure V).map (T_opt_k k t)) = (σ : Measure V) := ((hk_spec k).1 t).2.1
      rw [h1, ← h_push, integral_map ((hk_spec k).1 t).1.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun y : V => ‖y‖ ^ 2) _)]
    rw [h_T_eq]
    linarith
  obtain ⟨B_D, hB_D_nn, hD_ev⟩ := hD_ev_bd
  obtain ⟨B_C, hB_C_nn, hC_ev⟩ := hC_ev_bd
  -- Pass `k → ∞` in `D_k t - D_k s = ∫ r in s..t, C_k_ext r`
  have hD_ftc : ∀ s t : Icc 0 T, D t - D s = ∫ r in s.1..t.1, C_ext r := fun s t => by
    have h_lhs : Tendsto (fun k => D_k k t - D_k k s) atTop (𝓝 (D t - D s)) :=
      (hDk_tend t).sub (hDk_tend s)
    have h_rhs : Tendsto (fun k => ∫ r in s.1..t.1, C_k_ext k r) atTop (𝓝 (∫ r in s.1..t.1, C_ext r)) := by
      have h_int_u : ∀ (u v : ℝ),
          Tendsto (fun k => ∫ r in uIoc u v, C_k_ext k r) atTop (𝓝 (∫ r in uIoc u v, C_ext r)) := fun u v => by
        have : IsFiniteMeasure (volume.restrict (uIoc u v)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
        refine tendsto_integral_filter_of_dominated_convergence (fun _ => B_C)
          (Eventually.of_forall fun k => (((hk_spec k).2.2.1.comp continuous_projIcc).aestronglyMeasurable))
          (hC_ev.mono fun k hk => ae_restrict_of_forall_mem measurableSet_uIoc fun r _ => by
            rw [Real.norm_eq_abs]; exact hk _)
          (integrable_const _)
          (Eventually.of_forall fun r => hCk_tend (projIcc 0 T hT_pos.le r))
      simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
      exact tendsto_const_nhds.smul (h_int_u s.1 t.1)
    have h_eq : (fun k => D_k k t - D_k k s) = fun k => ∫ r in s.1..t.1, C_k_ext k r :=
      funext fun k => (hk_spec k).2.2.2.2.1 s t
    rw [h_eq] at h_lhs
    exact tendsto_nhds_unique h_lhs h_rhs
  have hD_deriv_within : ∀ t ∈ Icc 0 T, HasDerivWithinAt D_ext (C_ext t) (Icc 0 T) t := fun t ht => by
    have hC_ext_cont : Continuous C_ext := hC_cont.comp continuous_projIcc
    let F_prim : ℝ → ℝ := fun s => D ⟨0, ⟨le_rfl, hT_pos.le⟩⟩ + ∫ r in (0 : ℝ)..s, C_ext r
    have hF_deriv : HasDerivAt F_prim (C_ext t) t := by
      have h0 := intervalIntegral.integral_hasDerivAt_right (hC_ext_cont.intervalIntegrable 0 t)
        (hC_ext_cont.stronglyMeasurableAtFilter _ _) hC_ext_cont.continuousAt
      simpa [F_prim] using h0.const_add (D ⟨0, ⟨le_rfl, hT_pos.le⟩⟩)
    refine hF_deriv.hasDerivWithinAt.congr (fun s hs => ?_) ?_
    · dsimp only [D_ext, F_prim]
      rw [projIcc_of_mem hT_pos.le hs]
      linarith [hD_ftc ⟨0, ⟨le_rfl, hT_pos.le⟩⟩ ⟨s, hs⟩]
    · dsimp only [D_ext, F_prim]
      rw [projIcc_of_mem hT_pos.le ht]
      linarith [hD_ftc ⟨0, ⟨le_rfl, hT_pos.le⟩⟩ ⟨t, ht⟩]
  have hD_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt D_ext (C_ext t) t := fun t ht =>
    (hD_deriv_within t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  -- `IntegrableOn` for `H_tot_ext`, `H_x_ext`, `H_v_ext`, and `Ctrl_ext`
  have hHtot_int : IntegrableOn H_tot_ext (Ioo 0 T) volume := by
    have hcont : ContinuousOn H_tot_ext (Icc 0 T) := by
      simpa only [uIcc_of_le hT_pos.le] using hH_ac.continuousOn
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hHx_int : IntegrableOn H_x_ext (Ioo 0 T) volume := by
    let H_x_k_ext : ℕ → ℝ → ℝ := fun k t => H_x_k k (projIcc 0 T hT_pos.le t)
    have h_meas : AEStronglyMeasurable H_x_ext (volume.restrict (Ioo 0 T)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (fun k => ((hk_spec k).2.2.2.2.2.2.2.1.comp continuous_projIcc).aestronglyMeasurable)
        (Eventually.of_forall fun t => hk_Hx_pt (projIcc 0 T hT_pos.le t))
    refine hHtot_int.mono' h_meas (ae_restrict_of_forall_mem measurableSet_Ioo fun t _ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    dsimp only [H_x_ext, H_tot_ext, H_x, H_tot]
    let ts := projIcc 0 T hT_pos.le t
    have : IsProbabilityMeasure (ν ts : Measure P) := (ν ts).prop
    have : IsProbabilityMeasure μ_X := isProbabilityMeasure_gibbsMeasure hZ
    have : IsProbabilityMeasure (stdGaussian V) := inferInstance
    have hsp_fst : (μ_spatial ts : Measure V) = (ν ts : Measure P).fst := by
      change ((ν ts).map Prod.fst : Measure V) = _
      rw [ProbabilityMeasure.toMeasure_map]; rfl
    rw [hsp_fst]
    exact ENNReal.toReal_mono (hkl_all ts).1 (klDiv_marginal_and_conditional_le.1)
  have hHv_int : IntegrableOn H_v_ext (Ioo 0 T) volume := by
    refine (hHtot_int.sub hHx_int).congr (Eventually.of_forall fun _ => ?_)
    rfl
  have hCtrl := ctrl_limit_of_recovery hT_pos hU hZ hσ2 ν g hg0 hmass hν W hW hcontrol
    ν_k ρ_k F_k R_bnd
    (fun k => (hk_props k).2.1) (fun k => (hk_props k).2.2.1) (fun k => (hk_props k).2.2.2.1)
    (fun k => (hk_props k).2.2.2.2.1) (fun k => (hk_props k).2.2.2.2.2.1)
    (fun k => (hk_props k).2.2.2.2.2.2.2.1) (fun k => (hk_props k).2.2.2.2.2.2.2.2.2.2.2.1)
    hk_w2_sup hk_wtL1 hk_eLp hν_w2.2 hν_w2.1
    T_opt_k (fun k t => ((hk_spec k).1 t).1) (fun k t => ((hk_spec k).1 t).2.1)
    (fun k t => ((hk_spec k).1 t).2.2) T_opt hT_meas hT_push hT_opt
  -- Pass `k → ∞` in the two comparison inequalities
  have hineq_both : ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      (∀ t, 0 ≤ η t) →
      (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t) +
          (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
        ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t ∧
      -(∫ t in Ioo 0 T, C_ext t * deriv η t) +
          (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
        ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t := by
    intro η hη_cd hη_supp hη_sub hη_nn
    have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    obtain ⟨M_η, hM_η⟩ := isCompact_Icc.bddAbove_image hη_cd.continuous.norm.continuousOn
    let B_η := max M_η 0
    have hη_bd : ∀ t ∈ Ioo 0 T, ‖η t‖ ≤ B_η := fun t ht =>
      (hM_η ⟨t, Ioo_subset_Icc_self ht, rfl⟩).trans (le_max_left _ _)
    have h_lim_D2 : Tendsto (fun k => ∫ t in Ioo 0 T, D_k_ext k t * deriv (deriv η) t) atTop
        (𝓝 (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t)) := by
      have hη2_cont : Continuous (fun t => deriv (deriv η) t) := by
        have h1 : ContDiff ℝ 1 (deriv η) := (contDiff_succ_iff_deriv (n := 1)).mp hη_cd |>.2.2
        exact (contDiff_succ_iff_deriv (n := 0)).mp h1 |>.2.2.continuous
      obtain ⟨M_d2, hM_d2⟩ := isCompact_Icc.bddAbove_image hη2_cont.norm.continuousOn
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => B_D * max M_d2 0)
        (Eventually.of_forall fun k => (((hk_spec k).2.1.comp continuous_projIcc).mul hη2_cont).aestronglyMeasurable)
        (hD_ev.mono fun k hk => ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (hk _) ((hM_d2 ⟨t, Ioo_subset_Icc_self ht, rfl⟩).trans (le_max_left _ _))
            (norm_nonneg _) (by positivity))
        (integrable_const _)
        (Eventually.of_forall fun t => (hDk_tend (projIcc 0 T hT_pos.le t)).mul_const _)
    have h_lim_C1 : Tendsto (fun k => -(∫ t in Ioo 0 T, C_k_ext k t * deriv η t)) atTop
        (𝓝 (-(∫ t in Ioo 0 T, C_ext t * deriv η t))) := by
      have hη1_cont : Continuous (deriv η) := ((contDiff_succ_iff_deriv (n := 1)).mp hη_cd).2.2.continuous
      obtain ⟨M_d1, hM_d1⟩ := isCompact_Icc.bddAbove_image hη1_cont.norm.continuousOn
      refine Tendsto.neg ?_
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => B_C * max M_d1 0)
        (Eventually.of_forall fun k => (((hk_spec k).2.2.1.comp continuous_projIcc).mul hη1_cont).aestronglyMeasurable)
        (hC_ev.mono fun k hk => ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (hk _) ((hM_d1 ⟨t, Ioo_subset_Icc_self ht, rfl⟩).trans (le_max_left _ _))
            (norm_nonneg _) (by positivity))
        (integrable_const _)
        (Eventually.of_forall fun t => (hCk_tend (projIcc 0 T hT_pos.le t)).mul_const _)
    have h_lim_Htot : Tendsto (fun k => ∫ t in Ioo 0 T, H_tot_k_ext k t * η t) atTop
        (𝓝 (∫ t in Ioo 0 T, H_tot_ext t * η t)) := by
      have h1 : ∀ k, IntegrableOn (fun t => H_tot_k_ext k t * η t) (Ioo 0 T) volume := fun k =>
        (((hk_spec k).2.2.2.2.2.2.1.comp continuous_projIcc).mul hη_cd.continuous).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have h2 : IntegrableOn (fun t => H_tot_ext t * η t) (Ioo 0 T) volume :=
        hHtot_int.bdd_mul hη_cd.continuous.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioo hη_bd) |>.congr
          (Eventually.of_forall fun _ => mul_comm _ _)
      have h_err : ∀ k, ‖(∫ t in Ioo 0 T, H_tot_k_ext k t * η t) - ∫ t in Ioo 0 T, H_tot_ext t * η t‖ ≤
          B_η * ∫ t in Ioo 0 T, |H_tot_k_ext k t - H_tot_ext t| := fun k => by
        rw [← integral_sub (h1 k) h2]
        have h_abs_int : IntegrableOn (fun t => |H_tot_k_ext k t - H_tot_ext t|) (Ioo 0 T) volume :=
          ((((hk_spec k).2.2.2.2.2.2.1.comp continuous_projIcc).integrableOn_Icc.mono_set Ioo_subset_Icc_self).sub
            hHtot_int).norm
        calc ‖∫ t in Ioo 0 T, (H_tot_k_ext k t * η t - H_tot_ext t * η t)‖
            ≤ ∫ t in Ioo 0 T, ‖H_tot_k_ext k t * η t - H_tot_ext t * η t‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t in Ioo 0 T, B_η * |H_tot_k_ext k t - H_tot_ext t| := by
              refine integral_mono_ae ((h1 k).sub h2).norm (h_abs_int.const_mul B_η) ?_
              refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
              dsimp only
              rw [← sub_mul, Real.norm_eq_abs, abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hη_bd t ht) (abs_nonneg _)
          _ = B_η * ∫ t in Ioo 0 T, |H_tot_k_ext k t - H_tot_ext t| := integral_const_mul _ _
      have hzero : Tendsto (fun k => B_η * ∫ t in Ioo 0 T, |H_tot_k_ext k t - H_tot_ext t|) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hk_Htot_L1
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero (fun _ => norm_nonneg _) h_err
    have h_lim_Hx : Tendsto (fun k => ∫ t in Ioo 0 T, (klDiv ((μ_sp_k k (projIcc 0 T hT_pos.le t) : Measure V)) μ_X).toReal * η t)
        atTop (𝓝 (∫ t in Ioo 0 T, H_x_ext t * η t)) := by
      have h1 : ∀ k, IntegrableOn (fun t => H_x_k k (projIcc 0 T hT_pos.le t) * η t) (Ioo 0 T) volume := fun k =>
        (((hk_spec k).2.2.2.2.2.2.2.1.comp continuous_projIcc).mul hη_cd.continuous).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have h2 : IntegrableOn (fun t => H_x_ext t * η t) (Ioo 0 T) volume :=
        hHx_int.bdd_mul hη_cd.continuous.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioo hη_bd) |>.congr
          (Eventually.of_forall fun _ => mul_comm _ _)
      have h_fst_eq : ∀ k (s : Icc 0 T), (μ_sp_k k s : Measure V) = (ν_k k s : Measure P).fst := fun k s => by
        change ((ν_k k s).map Prod.fst : Measure V) = _; rw [ProbabilityMeasure.toMeasure_map]; rfl
      have h_fst_orig : ∀ s : Icc 0 T, (μ_spatial s : Measure V) = (ν s : Measure P).fst := fun s => by
        change ((ν s).map Prod.fst : Measure V) = _; rw [ProbabilityMeasure.toMeasure_map]; rfl
      have hk_Hx_L1' : Tendsto (fun k => ∫ t in Ioo 0 T, |H_x_k k (projIcc 0 T hT_pos.le t) - H_x_ext t|) atTop (𝓝 0) := by
        simpa only [H_x_k, H_x_ext, H_x, h_fst_eq, h_fst_orig] using hk_Hx_L1
      have h_err : ∀ k, ‖(∫ t in Ioo 0 T, H_x_k k (projIcc 0 T hT_pos.le t) * η t) - ∫ t in Ioo 0 T, H_x_ext t * η t‖ ≤
          B_η * ∫ t in Ioo 0 T, |H_x_k k (projIcc 0 T hT_pos.le t) - H_x_ext t| := fun k => by
        rw [← integral_sub (h1 k) h2]
        have h_abs_int : IntegrableOn (fun t => |H_x_k k (projIcc 0 T hT_pos.le t) - H_x_ext t|) (Ioo 0 T) volume :=
          ((((hk_spec k).2.2.2.2.2.2.2.1.comp continuous_projIcc).integrableOn_Icc.mono_set Ioo_subset_Icc_self).sub
            hHx_int).norm
        calc ‖∫ t in Ioo 0 T, (H_x_k k (projIcc 0 T hT_pos.le t) * η t - H_x_ext t * η t)‖
            ≤ ∫ t in Ioo 0 T, ‖H_x_k k (projIcc 0 T hT_pos.le t) * η t - H_x_ext t * η t‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t in Ioo 0 T, B_η * |H_x_k k (projIcc 0 T hT_pos.le t) - H_x_ext t| := by
              refine integral_mono_ae ((h1 k).sub h2).norm (h_abs_int.const_mul B_η) ?_
              refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
              dsimp only
              rw [← sub_mul, Real.norm_eq_abs, abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hη_bd t ht) (abs_nonneg _)
          _ = B_η * ∫ t in Ioo 0 T, |H_x_k k (projIcc 0 T hT_pos.le t) - H_x_ext t| := integral_const_mul _ _
      have hzero : Tendsto (fun k => B_η * ∫ t in Ioo 0 T, |H_x_k k (projIcc 0 T hT_pos.le t) - H_x_ext t|) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hk_Hx_L1'
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero (fun _ => norm_nonneg _) h_err
    have h_lim_KD : Tendsto (fun k => ∫ t in Ioo 0 T, (-H_σ + K * D_k_ext k t) * η t) atTop
        (𝓝 (∫ t in Ioo 0 T, (-H_σ + K * D_ext t) * η t)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (|H_σ| + |K| * B_D) * B_η)
        (Eventually.of_forall fun k =>
          ((continuous_const.add (continuous_const.mul ((hk_spec k).2.1.comp continuous_projIcc))).mul
            hη_cd.continuous).aestronglyMeasurable)
        (hD_ev.mono fun k hk => ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          refine mul_le_mul ?_ (hη_bd t ht) (abs_nonneg _) (by positivity)
          calc |-H_σ + K * D_k_ext k t| ≤ |-H_σ| + |K * D_k_ext k t| := abs_add_le _ _
            _ = |H_σ| + |K| * |D_k_ext k t| := by rw [abs_neg, abs_mul]
            _ ≤ |H_σ| + |K| * B_D := by gcongr; exact hk _)
        (integrable_const _)
        (Eventually.of_forall fun t =>
          (tendsto_const_nhds.add (tendsto_const_nhds.mul (hDk_tend (projIcc 0 T hT_pos.le t)))).mul_const _)
    have h_lim_Ctrl := hCtrl.2.2 η hη_cd hη_supp hη_sub hη_nn
    have h_lim_L : Tendsto (fun k => ∫ t in Ioo 0 T, (H_tot_k_ext k t - H_σ + K * D_k_ext k t) * η t) atTop
        (𝓝 (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t)) := by
      have h_eqk : ∀ k, (∫ t in Ioo 0 T, (H_tot_k_ext k t - H_σ + K * D_k_ext k t) * η t) =
          (∫ t in Ioo 0 T, H_tot_k_ext k t * η t) + (∫ t in Ioo 0 T, (-H_σ + K * D_k_ext k t) * η t) := fun k => by
        have h1 : IntegrableOn (fun t => H_tot_k_ext k t * η t) (Ioo 0 T) volume :=
          (((hk_spec k).2.2.2.2.2.2.1.comp continuous_projIcc).mul hη_cd.continuous).integrableOn_Icc.mono_set
            Ioo_subset_Icc_self
        have h2 : IntegrableOn (fun t => (-H_σ + K * D_k_ext k t) * η t) (Ioo 0 T) volume :=
          (((continuous_const.add (continuous_const.mul ((hk_spec k).2.1.comp continuous_projIcc))).mul
            hη_cd.continuous)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        rw [← integral_add h1 h2]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only [Pi.add_apply]; ring
      have h_eqlim : (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) =
          (∫ t in Ioo 0 T, H_tot_ext t * η t) + (∫ t in Ioo 0 T, (-H_σ + K * D_ext t) * η t) := by
        have h1 : IntegrableOn (fun t => H_tot_ext t * η t) (Ioo 0 T) volume :=
          hHtot_int.bdd_mul hη_cd.continuous.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioo hη_bd) |>.congr
            (Eventually.of_forall fun _ => mul_comm _ _)
        have h2 : IntegrableOn (fun t => (-H_σ + K * D_ext t) * η t) (Ioo 0 T) volume :=
          (((continuous_const.add (continuous_const.mul (hD_cont.comp continuous_projIcc))).mul
            hη_cd.continuous)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        rw [← integral_add h1 h2]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only [Pi.add_apply]; ring
      simp_rw [h_eqk, h_eqlim]
      exact h_lim_Htot.add h_lim_KD
    have h_lim_Hv : Tendsto (fun k => ∫ t in Ioo 0 T, (3 * H_v_k_ext k t) * η t) atTop
        (𝓝 (∫ t in Ioo 0 T, (3 * H_v_ext t) * η t)) := by
      have h_eqk : ∀ k, (∫ t in Ioo 0 T, (3 * H_v_k_ext k t) * η t) =
          3 * ((∫ t in Ioo 0 T, H_tot_k_ext k t * η t) - (∫ t in Ioo 0 T, H_x_k k (projIcc 0 T hT_pos.le t) * η t)) := fun k => by
        have h1 : IntegrableOn (fun t => H_tot_k_ext k t * η t) (Ioo 0 T) volume :=
          (((hk_spec k).2.2.2.2.2.2.1.comp continuous_projIcc).mul hη_cd.continuous).integrableOn_Icc.mono_set
            Ioo_subset_Icc_self
        have h2 : IntegrableOn (fun t => H_x_k k (projIcc 0 T hT_pos.le t) * η t) (Ioo 0 T) volume :=
          (((hk_spec k).2.2.2.2.2.2.2.1.comp continuous_projIcc).mul hη_cd.continuous).integrableOn_Icc.mono_set
            Ioo_subset_Icc_self
        rw [← integral_sub h1 h2, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only [Pi.sub_apply, H_v_k_ext, H_v_k, H_tot_k_ext]; ring
      have h_eqlim : (∫ t in Ioo 0 T, (3 * H_v_ext t) * η t) =
          3 * ((∫ t in Ioo 0 T, H_tot_ext t * η t) - (∫ t in Ioo 0 T, H_x_ext t * η t)) := by
        have h1 : IntegrableOn (fun t => H_tot_ext t * η t) (Ioo 0 T) volume :=
          hHtot_int.bdd_mul hη_cd.continuous.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioo hη_bd) |>.congr
            (Eventually.of_forall fun _ => mul_comm _ _)
        have h2 : IntegrableOn (fun t => H_x_ext t * η t) (Ioo 0 T) volume :=
          hHx_int.bdd_mul hη_cd.continuous.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioo hη_bd) |>.congr
            (Eventually.of_forall fun _ => mul_comm _ _)
        rw [← integral_sub h1 h2, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only [Pi.sub_apply, H_v_ext, H_v, H_tot_ext, H_x_ext]; ring
      simp_rw [h_eqk, h_eqlim]
      exact tendsto_const_nhds.mul (h_lim_Htot.sub h_lim_Hx)
    have h_lim_R : Tendsto (fun k => ∫ t in Ioo 0 T, (3 * H_v_k_ext k t + Ctrl_k_ext k t) * η t) atTop
        (𝓝 (∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t)) := by
      have h_eqk : ∀ k, (∫ t in Ioo 0 T, (3 * H_v_k_ext k t + Ctrl_k_ext k t) * η t) =
          (∫ t in Ioo 0 T, (3 * H_v_k_ext k t) * η t) + (∫ t in Ioo 0 T, Ctrl_k_ext k t * η t) := fun k => by
        have h1 : IntegrableOn (fun t => (3 * H_v_k_ext k t) * η t) (Ioo 0 T) volume :=
          ((continuous_const.mul ((hk_spec k).2.2.2.2.2.2.2.2.1.comp continuous_projIcc)).mul
            hη_cd.continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have h2 : IntegrableOn (fun t => Ctrl_k_ext k t * η t) (Ioo 0 T) volume :=
          ((hk_spec k).2.2.2.2.2.2.2.2.2.1.bdd_mul hη_cd.continuous.aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioo hη_bd)).congr (Eventually.of_forall fun _ => mul_comm _ _)
        rw [← integral_add h1 h2]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only [Pi.add_apply]; ring
      have h_eqlim : (∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t) =
          (∫ t in Ioo 0 T, (3 * H_v_ext t) * η t) + (∫ t in Ioo 0 T, Ctrl_ext t * η t) := by
        have h1 : IntegrableOn (fun t => (3 * H_v_ext t) * η t) (Ioo 0 T) volume :=
          ((hHv_int.const_mul 3).bdd_mul hη_cd.continuous.aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioo hη_bd)).congr (Eventually.of_forall fun _ => mul_comm _ _)
        have h2 : IntegrableOn (fun t => Ctrl_ext t * η t) (Ioo 0 T) volume :=
          (hCtrl.1.bdd_mul hη_cd.continuous.aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioo hη_bd)).congr (Eventually.of_forall fun _ => mul_comm _ _)
        rw [← integral_add h1 h2]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only [Pi.add_apply]; ring
      simp_rw [h_eqk, h_eqlim]
      have h_lim_Ctrl' : Tendsto (fun k => ∫ t in Ioo 0 T, Ctrl_k_ext k t * η t) atTop
          (𝓝 (∫ t in Ioo 0 T, Ctrl_ext t * η t)) := by
        have h_eq_ctrlk : ∀ k, (∫ t in Ioo 0 T, Ctrl_k_ext k t * η t) =
            ∫ t in Ioo 0 T, (∫ z : P, ⟪F_k k (t, z), z.1 - T_opt_k k (projIcc 0 T hT_pos.le t) z.1⟫) * η t := fun k => by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          dsimp only [Ctrl_k_ext, Ctrl_k]
          rw [congrArg Subtype.val (projIcc_of_mem hT_pos.le (Ioo_subset_Icc_self ht))]
        simp_rw [h_eq_ctrlk]
        simpa only [Ctrl_ext, μ, gibbsMeasure] using h_lim_Ctrl
      exact h_lim_Hv.add h_lim_Ctrl'
    refine ⟨le_of_tendsto_of_tendsto' (h_lim_D2.add h_lim_L) h_lim_R fun k => ((hk_spec k).2.2.2.2.2.2.2.2.2.2 η hη_cd hη_supp hη_sub hη_nn).1,
      le_of_tendsto_of_tendsto' (h_lim_C1.add h_lim_L) h_lim_R fun k => ((hk_spec k).2.2.2.2.2.2.2.2.2.2 η hη_cd hη_supp hη_sub hη_nn).2⟩
  -- Deduce `BoundedVariationOn C_ext (Icc 0 T)` from the first-order distributional inequality
  have hC_bv : BoundedVariationOn C_ext (Icc 0 T) := by
    let f_bv : ℝ → ℝ := fun t => (3 * H_v_ext t + Ctrl_ext t) - (H_tot_ext t - H_σ + K * D_ext t)
    have hf_bv_int : IntegrableOn f_bv (Ioo 0 T) volume := by
      have hKD_int : IntegrableOn (fun t => H_tot_ext t - H_σ + K * D_ext t) (Ioo 0 T) volume :=
        (hHtot_int.sub ((integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)))).add
          ((continuous_const.mul (hD_cont.comp continuous_projIcc)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      exact ((hHv_int.const_mul 3).add hCtrl.1).sub hKD_int
    refine boundedVariationOn_of_distributional_deriv_le hT_pos.le
      (hC_cont.comp continuous_projIcc).continuousOn hf_bv_int fun η hη_cd hη_supp hη_sub hη_nn => ?_
    have h_ineq1 := (hineq_both η hη_cd hη_supp hη_sub hη_nn).2
    have hL_int : IntegrableOn (fun t => (H_tot_ext t - H_σ + K * D_ext t) * η t) (Ioo 0 T) volume :=
      (((hHtot_int.sub (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))).add
        ((continuous_const.mul (hD_cont.comp continuous_projIcc)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)).bdd_mul
        hη_cd.continuous.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioo
          fun t ht => (isCompact_Icc.bddAbove_image hη_cd.continuous.norm.continuousOn).choose_spec
            ⟨t, Ioo_subset_Icc_self ht, rfl⟩)).congr (Eventually.of_forall fun _ => mul_comm _ _)
    have hR_int : IntegrableOn (fun t => (3 * H_v_ext t + Ctrl_ext t) * η t) (Ioo 0 T) volume :=
      (((hHv_int.const_mul 3).add hCtrl.1).bdd_mul hη_cd.continuous.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
          (isCompact_Icc.bddAbove_image hη_cd.continuous.norm.continuousOn).choose_spec
            ⟨t, Ioo_subset_Icc_self ht, rfl⟩)).congr (Eventually.of_forall fun _ => mul_comm _ _)
    rw [show (fun t => f_bv t * η t) = fun t => (3 * H_v_ext t + Ctrl_ext t) * η t -
        (H_tot_ext t - H_σ + K * D_ext t) * η t from funext fun t => by dsimp only [f_bv]; ring,
      integral_sub hR_int hL_int]
    linarith [h_ineq1]
  exact ⟨hD_cont, hC_cont, hD_deriv_within, hD_deriv, hD_ftc, hC_bv, hkl_all,
    ⟨hHtot_int, hHx_int, hHv_int, hCtrl.1⟩, hCtrl.2.1, hineq_both⟩

end MainTheorem

end SpaceTimeHWI.Kinetic

end



