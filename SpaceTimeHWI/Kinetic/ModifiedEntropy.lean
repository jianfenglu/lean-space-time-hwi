/-
Controlled modified entropy estimate (Proposition 6.1, `prop:heavy-ball`) for underdamped
Langevin dynamics with strongly convex potential and finite-energy velocity control.
-/
module

public import SpaceTimeHWI.Probability.StrongConvexTalagrand
public import SpaceTimeHWI.Probability.ConditionalGaussianHWI
public import SpaceTimeHWI.Probability.WeakGibbsScore
public import SpaceTimeHWI.Probability.GibbsWeakRatio
public import SpaceTimeHWI.Kinetic.SpaceTimeHWI
public import SpaceTimeHWI.Kinetic.GibbsJointFields
import SpaceTimeHWI.Kinetic.GibbsSourceCurrent
import SpaceTimeHWI.Analysis.WeakGradientLocality
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlled modified entropy estimate (Proposition 6.1, `prop:heavy-ball`)

Under smooth `K`-strong convexity (`K > 0`) and friction `γ > 0`, for any narrowly
continuous probability curve `ν_t = g_t μ` with `Ent_μ(g_0) < ∞` (`ν_0 ∈ P_2` is
derived internally), finite integrated velocity Fisher information, and a measurable velocity control `u`
with finite kinetic energy `∫₀ᵀ ∫ g_t |u_t|² dμ dt < ∞` solving the weak controlled
Langevin PDE `(∂_t + L_a) g = γ L_s g + ∇_v*(g u)`:

1. `velocityLaplacian`: formal coordinate-sum velocity Laplacian `Δ_v φ`.
2. `exp_decay_of_distributional_deriv_add_le`: distributional integrating factor
   turning `-(∫ H η') + λ (∫ H η) ≤ ∫ r η` into pointwise exponential decay.
3. `weak_langevin_pde_iff_controlled_current`: exact equivalence between the weak
   controlled Langevin PDE and the continuity equation with current
   `W_ctrl = g u - γ ∇_v g` (`f • u - (γ * 2 √f) • H`).
4. `controlled_modified_entropy_estimate`: **Proposition 6.1** (`prop:heavy-ball`),
   proving continuity and `BV` regularity of
   `H_β(ν_t) = Ent_μ(g_t) + β C_{μ_X}(g_t) + β γ D_{μ_X}(g_t)`,
   equivalence `Ent_μ(g_t) / 2 ≤ H_β(ν_t) ≤ 2 Ent_μ(g_t)`,
   distributional dissipation `d/dt H_β + (β / 2) H_β ≤ (C / γ) ∫ g_t |u_t|² dμ`,
   and the integrated exponential decay estimate on `[0, T]`.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Kinetic
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology Distributions BigOperators

namespace SpaceTimeHWI.Kinetic

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

section DefinitionsAndDistributionalDecay

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The velocity Laplacian `Δ_v φ = ∑ᵢ ∂²_{vᵢ vᵢ} φ` of a phase-space-time test function. -/
@[expose] noncomputable def velocityLaplacian
    (φ : Z → ℝ) (p : Z) : ℝ :=
  ∑ i : Fin d,
    fderiv ℝ (fun q : Z => fderiv ℝ φ q (0, (0, EuclideanSpace.single i (1 : ℝ)))) p
      (0, (0, EuclideanSpace.single i (1 : ℝ)))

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

private lemma boundedVariationOn_const_loc (c : ℝ) (s : Set ℝ) :
    BoundedVariationOn (fun _ => c) s := by
  unfold BoundedVariationOn eVariationOn
  simp [edist_self]

private lemma boundedVariationOn_add_loc {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun t => f t + g t) s :=
  ((eVariationOn_add_le f g s).trans_lt (ENNReal.add_lt_top.mpr ⟨hf.lt_top, hg.lt_top⟩)).ne

private lemma boundedVariationOn_neg_loc {g : ℝ → ℝ} {s : Set ℝ}
    (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun t => -g t) s := by
  simpa [BoundedVariationOn, eVariationOn_neg] using hg

private lemma boundedVariationOn_sub_loc {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun t => f t - g t) s := by
  simpa only [sub_eq_add_neg] using boundedVariationOn_add_loc hf (boundedVariationOn_neg_loc hg)

private lemma boundedVariationOn_smul_loc {c : ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (hf : BoundedVariationOn f s) :
    BoundedVariationOn (fun t => c * f t) s := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul]
    exact boundedVariationOn_const_loc 0 s
  · have hev : eVariationOn (fun t => c * f t) s = ENNReal.ofReal |c| * eVariationOn f s := by
      unfold eVariationOn
      rw [ENNReal.mul_iSup]
      refine iSup_congr fun p => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
        show c * f (p.2.1 (i + 1)) - c * f (p.2.1 i) = c * (f (p.2.1 (i + 1)) - f (p.2.1 i)) by ring,
        abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    unfold BoundedVariationOn
    rw [hev]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf

private lemma boundedVariationOn_congr_loc {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : BoundedVariationOn f s) (heq : ∀ t ∈ s, g t = f t) :
    BoundedVariationOn g s := by
  have h : eVariationOn g s = eVariationOn f s := by
    unfold eVariationOn
    refine iSup_congr fun p => Finset.sum_congr rfl fun i _ => ?_
    rw [heq _ (p.2.2.2 (i + 1)), heq _ (p.2.2.2 i)]
  simpa [BoundedVariationOn, h] using hf

private lemma boundedVariationOn_intervalIntegral_loc {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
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
    have hdiff : (∫ r in (0 : ℝ)..t, h r) - (∫ r in (0 : ℝ)..s, h r) = ∫ r in s..t, h r :=
      intervalIntegral.integral_interval_sub_left
        (hii.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hT ▸ ht)))
        (hii.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hT ▸ hs)))
    have hnn : 0 ≤ ∫ r in s..t, h r :=
      intervalIntegral.integral_nonneg hst fun r _ => hh_nn r
    linarith
  have hfp_bv := hb_nonneg (fun r => le_max_right _ _) hfp_int
  have hfm_bv := hb_nonneg (fun r => le_max_right _ _) hfm_int
  have hrew : ∀ t ∈ Icc 0 T, (∫ r in (0 : ℝ)..t, f r) =
      (∫ r in (0 : ℝ)..t, fp r) - ∫ r in (0 : ℝ)..t, fm r := fun t ht => by
    have hii_p : IntervalIntegrable fp volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).2 hfp_int).mono_set
        (uIcc_subset_uIcc_left (uIcc_of_le hT ▸ ht))
    have hii_m : IntervalIntegrable fm volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).2 hfm_int).mono_set
        (uIcc_subset_uIcc_left (uIcc_of_le hT ▸ ht))
    rw [← intervalIntegral.integral_sub hii_p hii_m]
    refine intervalIntegral.integral_congr fun r _ => ?_
    dsimp only [fp, fm]
    simp only [max_def]
    split_ifs <;> linarith
  exact boundedVariationOn_congr_loc (boundedVariationOn_sub_loc hfp_bv hfm_bv) hrew

private lemma integral_Ioo_mul_deriv_of_intervalIntegral
    {T : ℝ} (hT : 0 < T) {H Φ : ℝ → ℝ}
    (hΦ : IntegrableOn Φ (Ioo 0 T) volume)
    (hH : ∀ t ∈ Icc 0 T, H t - H 0 = ∫ r in (0 : ℝ)..t, Φ r)
    {η : ℝ → ℝ} (hη_cd : ContDiff ℝ 2 η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ioo 0 T) :
    -(∫ t in Ioo 0 T, H t * deriv η t) = ∫ r in Ioo 0 T, Φ r * η r := by
  have hη0 : η 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hη_sub h).1.false
  have hηT : η T = 0 := image_eq_zero_of_notMem_tsupport fun h => (hη_sub h).2.false
  have hd_cont : Continuous (deriv η) := hη_cd.continuous_deriv (by norm_num)
  have hd_supp : HasCompactSupport (deriv η) := hη_supp.deriv
  have hd_int : IntegrableOn (deriv η) (Ioo 0 T) volume :=
    (hd_cont.integrable_of_hasCompactSupport hd_supp).integrableOn
  have hconst_int : IntegrableOn (fun t => H 0 * deriv η t) (Ioo 0 T) volume :=
    hd_int.const_mul (H 0)
  have hprim_cont : ContinuousOn (fun t => ∫ r in (0 : ℝ)..t, Φ r) (Icc 0 T) := by
    have hii : IntervalIntegrable Φ volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hΦ
    simpa only [uIcc_of_le hT.le] using
      (hii.absolutelyContinuousOnInterval_intervalIntegral (by simp [hT.le])).continuousOn
  have hprim_int : IntegrableOn (fun t => (∫ r in (0 : ℝ)..t, Φ r) * deriv η t) (Ioo 0 T) volume :=
    (hprim_cont.mul hd_cont.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hsplit : (∫ t in Ioo 0 T, H t * deriv η t) =
      (∫ t in Ioo 0 T, H 0 * deriv η t) +
        ∫ t in Ioo 0 T, (∫ r in (0 : ℝ)..t, Φ r) * deriv η t := by
    have heq : EqOn (fun t => H t * deriv η t)
        (fun t => H 0 * deriv η t + (∫ r in (0 : ℝ)..t, Φ r) * deriv η t) (Ioo 0 T) := fun t ht => by
      have h1 := hH t (Ioo_subset_Icc_self ht)
      linear_combination deriv η t * h1
    rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_add hconst_int hprim_int]
  have h0_eq : (∫ t in Ioo 0 T, H 0 * deriv η t) = 0 := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_deriv_eq_sub (fun x _ => hη_cd.differentiable (by norm_num) x)
        ((hd_cont.continuousOn).intervalIntegrable),
      hηT, hη0, sub_zero, mul_zero]
  let τ : Measure ℝ := volume.restrict (Ioo 0 T)
  have : IsFiniteMeasure τ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let K : ℝ × ℝ → ℝ := fun p => if p.1 < p.2 then Φ p.1 * deriv η p.2 else 0
  have hprod_int : Integrable (fun p : ℝ × ℝ => Φ p.1 * deriv η p.2) (τ.prod τ) :=
    hΦ.mul_prod hd_int
  have hK_int : Integrable K (τ.prod τ) := by
    refine (hprod_int.indicator (measurableSet_lt measurable_fst measurable_snd)).congr ?_
    filter_upwards with p
    simp [K, Set.indicator]
  have hI1 : (∫ p : ℝ × ℝ, K p ∂(τ.prod τ)) =
      ∫ t in Ioo 0 T, (∫ r in (0 : ℝ)..t, Φ r) * deriv η t := by
    rw [integral_prod_symm _ hK_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have h_inner : (∫ r : ℝ, K (r, t) ∂τ) = (∫ r in Ioo 0 T, if r < t then Φ r else 0) * deriv η t := by
      have hrew : (fun r : ℝ => K (r, t)) = fun r : ℝ => (if r < t then Φ r else 0) * deriv η t := by
        funext r; dsimp only [K]; split_ifs <;> ring
      rw [hrew, integral_mul_const]
    have h_int_r : (∫ r in Ioo 0 T, if r < t then Φ r else 0) = ∫ r in (0 : ℝ)..t, Φ r := by
      rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
        ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      by_cases hr0 : 0 < r <;> by_cases hrt : r < t
      · simp [Set.indicator, hr0, hrt, hrt.trans ht.2]
      · simp [Set.indicator, hr0, hrt]
      · simp [Set.indicator, hr0, hrt]
      · simp [Set.indicator, hr0, hrt]
    rw [h_inner, h_int_r]
  have hI2 : (∫ p : ℝ × ℝ, K p ∂(τ.prod τ)) = - ∫ r in Ioo 0 T, Φ r * η r := by
    rw [integral_prod _ hK_int, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have h_inner : (∫ t : ℝ, K (r, t) ∂τ) = Φ r * ∫ t in Ioo 0 T, if r < t then deriv η t else 0 := by
      have hrew : (fun t : ℝ => K (r, t)) = fun t : ℝ => Φ r * (if r < t then deriv η t else 0) := by
        funext t; dsimp only [K]; split_ifs <;> ring
      rw [hrew, integral_const_mul]
    have h_int_t : (∫ t in Ioo 0 T, if r < t then deriv η t else 0) = -η r := by
      have hsub : (∫ t in Ioo 0 T, if r < t then deriv η t else 0) = ∫ t in Ioo r T, deriv η t := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        by_cases hrt : r < t <;> by_cases htT : t < T
        · simp [Set.indicator, hrt, htT, hr.1.trans hrt]
        · simp [Set.indicator, hrt, htT]
        · simp [Set.indicator, hrt, htT]
        · simp [Set.indicator, hrt, htT]
      rw [hsub, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.2.le,
        intervalIntegral.integral_deriv_eq_sub (fun x _ => hη_cd.differentiable (by norm_num) x)
          ((hd_cont.continuousOn).intervalIntegrable),
        hηT, zero_sub]
    rw [h_inner, h_int_t]
    ring
  linarith [hsplit, h0_eq, hI1, hI2]

/-- **Distributional exponential decay (integrating factor)**:
If `-(∫ H η') + λ (∫ H η) ≤ ∫ r η` in `D'(0, T)` for all nonnegative `η ∈ C_c²(0, T)`,
with `H` continuous on `[0, T]` and `r ∈ L¹(0, T)`, then for every `0 ≤ s ≤ t ≤ T`,
`H t ≤ exp (-λ (t - s)) * H s + ∫_s^t exp (-λ (t - τ)) * r τ dτ`. -/
theorem exp_decay_of_distributional_deriv_add_le
    {T : ℝ} (hT : 0 ≤ T) (lam : ℝ) {H r : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Icc 0 T))
    (hr_int : IntegrableOn r (Ioo 0 T) volume)
    (hdist : ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      (∀ t, 0 ≤ η t) →
      -(∫ t in Ioo 0 T, H t * deriv η t) + lam * (∫ t in Ioo 0 T, H t * η t) ≤
        ∫ t in Ioo 0 T, r t * η t) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      H t ≤ Real.exp (-lam * (t - s)) * H s +
        ∫ τ in s..t, Real.exp (-lam * (t - τ)) * r τ := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hslt
  · simp
  let L : ℝ := t - s
  have hL_pos : 0 < L := sub_pos.mpr hslt
  let C_tilde : ℝ → ℝ := fun τ => Real.exp (lam * τ) * H (s + τ)
  let f_tilde : ℝ → ℝ := fun τ => Real.exp (lam * τ) * r (s + τ)
  have hC_cont : ContinuousOn C_tilde (Icc 0 L) := by
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
    refine hH_cont.comp (continuous_const.add continuous_id).continuousOn fun τ hτ => ?_
    exact ⟨by linarith [hs.1, hτ.1], by dsimp only [L] at hτ; linarith [ht.2, hτ.2]⟩
  have hr_ii : IntervalIntegrable r volume s t :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).2 hr_int).mono_set
      (by rw [uIcc_of_le hslt.le, uIcc_of_le hT]; exact fun x hx => ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩)
  have hf_shift_ii : IntervalIntegrable (fun x => Real.exp (lam * (x - s)) * r x) volume s t :=
    hr_ii.continuousOn_mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hf_tilde_ii : IntervalIntegrable f_tilde volume 0 L := by
    have hcomp := hf_shift_ii.comp_add_left s
    rw [sub_self] at hcomp
    refine hcomp.congr fun τ _ => ?_
    dsimp only [f_tilde, Function.comp_def]
    congr 2; ring
  have hf_tilde_int : IntegrableOn f_tilde (Ioo 0 L) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL_pos.le).1 hf_tilde_ii
  have hdist_tilde : ∀ η₀ : ℝ → ℝ, ContDiff ℝ 2 η₀ → HasCompactSupport η₀ →
      tsupport η₀ ⊆ Ioo 0 L → (∀ τ, 0 ≤ η₀ τ) →
      -(∫ τ in Ioo 0 L, C_tilde τ * deriv η₀ τ) ≤ ∫ τ in Ioo 0 L, f_tilde τ * η₀ τ := by
    intro η₀ hη₀_cd hη₀_supp hη₀_sub hη₀_nn
    let η : ℝ → ℝ := fun y => Real.exp (lam * (y - s)) * η₀ (y - s)
    have hshift_cd : ContDiff ℝ 2 (fun y : ℝ => y - s) := contDiff_id.sub contDiff_const
    have hexp_cd : ContDiff ℝ 2 (fun y : ℝ => Real.exp (lam * (y - s))) :=
      (contDiff_const.mul hshift_cd).exp
    have hη_cd : ContDiff ℝ 2 η := hexp_cd.mul (hη₀_cd.comp hshift_cd)
    have hη_supp : HasCompactSupport η := by
      have hts : tsupport (fun y => η₀ (y - s)) ⊆ Ioo s t := by
        refine (tsupport_comp_subset_preimage η₀ (continuous_id.sub continuous_const)).trans fun y hy => ?_
        have h1 := hη₀_sub hy
        change 0 < y - s ∧ y - s < t - s at h1
        exact ⟨by linarith, by linarith⟩
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := s) (b := t)) fun y hy => ?_
      have h0 : η₀ (y - s) ≠ 0 := right_ne_zero_of_mul hy
      exact Ioo_subset_Icc_self (hts (subset_tsupport _ h0))
    have hη_sub : tsupport η ⊆ Ioo 0 T := by
      have hsub1 : tsupport η ⊆ tsupport (fun y => η₀ (y - s)) :=
        tsupport_mul_subset_right.trans (subset_refl _)
      have hsub2 : tsupport (fun y => η₀ (y - s)) ⊆ Ioo s t := by
        refine (tsupport_comp_subset_preimage η₀ (continuous_id.sub continuous_const)).trans fun y hy => ?_
        have h1 := hη₀_sub hy
        change 0 < y - s ∧ y - s < t - s at h1
        exact ⟨by linarith, by linarith⟩
      exact (hsub1.trans hsub2).trans fun y hy => ⟨by linarith [hs.1, hy.1], by linarith [ht.2, hy.2]⟩
    have hη_nn : ∀ y, 0 ≤ η y := fun y => mul_nonneg (Real.exp_pos _).le (hη₀_nn _)
    have hderiv_η (y : ℝ) : deriv η y =
        lam * η y + Real.exp (lam * (y - s)) * deriv η₀ (y - s) := by
      have h1 : HasDerivAt (fun x => Real.exp (lam * (x - s))) (lam * Real.exp (lam * (y - s))) y := by
        have ha : HasDerivAt (fun x => lam * (x - s)) lam y := by
          simpa using ((hasDerivAt_id y).sub_const s).const_mul lam
        simpa [mul_comm] using ha.exp
      have h2 : HasDerivAt (fun x => η₀ (x - s)) (deriv η₀ (y - s)) y := by
        have hd : HasDerivAt η₀ (deriv η₀ (y - s)) (y - s) :=
          (hη₀_cd.differentiable (by norm_num) (y - s)).hasDerivAt
        simpa [Function.comp_def, mul_one] using hd.comp y ((hasDerivAt_id y).sub_const s)
      have hm : HasDerivAt η
          (lam * Real.exp (lam * (y - s)) * η₀ (y - s) +
            Real.exp (lam * (y - s)) * deriv η₀ (y - s)) y := h1.mul h2
      rw [hm.deriv]
      dsimp only [η]; ring
    have hη_int : IntegrableOn (fun y => H y * η y) (Ioo 0 T) volume :=
      (hH_cont.mul hη_cd.continuous.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h_tested := hdist η hη_cd hη_supp hη_sub hη_nn
    have h_lhs_eq : -(∫ y in Ioo 0 T, H y * deriv η y) + lam * (∫ y in Ioo 0 T, H y * η y) =
        -(∫ y in Ioo 0 T, (Real.exp (lam * (y - s)) * H y) * deriv η₀ (y - s)) := by
      have hrew : (fun y => H y * deriv η y) = fun y =>
          lam * (H y * η y) + (Real.exp (lam * (y - s)) * H y) * deriv η₀ (y - s) := funext fun y => by
        rw [hderiv_η y]; ring
      have h1_int : IntegrableOn (fun y => lam * (H y * η y)) (Ioo 0 T) volume := hη_int.const_mul lam
      have h2_int : IntegrableOn (fun y => (Real.exp (lam * (y - s)) * H y) * deriv η₀ (y - s))
          (Ioo 0 T) volume := by
        have hc : Continuous (fun y => Real.exp (lam * (y - s)) * deriv η₀ (y - s)) :=
          (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
            ((hη₀_cd.continuous_deriv (by norm_num)).comp (continuous_id.sub continuous_const))
        exact ((hH_cont.mul hc.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
          (fun y _ => by dsimp only [Pi.mul_apply]; ring) measurableSet_Ioo
      rw [hrew, integral_add h1_int h2_int, integral_const_mul]
      ring
    have h_supp_sub : ∀ y ∉ Ioo s t, deriv η₀ (y - s) = 0 ∧ η₀ (y - s) = 0 := fun y hy => by
      have hnt : y - s ∉ tsupport η₀ := fun h => by
        have h1 := hη₀_sub h
        dsimp only [L] at h1
        exact hy ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hnt' : y - s ∉ tsupport (deriv η₀) := fun h => hnt (tsupport_deriv_subset (f := η₀) h)
      exact ⟨image_eq_zero_of_notMem_tsupport hnt', image_eq_zero_of_notMem_tsupport hnt⟩
    have hshift_eq : ∀ (g : ℝ → ℝ), (∀ y ∉ Ioo s t, g y = 0) →
        (∫ y in Ioo 0 T, g y) = ∫ τ in Ioo 0 L, g (s + τ) := fun g hg_supp => by
      have h1 : (∫ y in Ioo 0 T, g y) = ∫ y in Ioo s t, g y := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        by_cases hyst : y ∈ Ioo s t
        · have hy0T : y ∈ Ioo 0 T := ⟨by linarith [hs.1, hyst.1], by linarith [ht.2, hyst.2]⟩
          simp [Set.indicator, hyst, hy0T]
        · simp [Set.indicator, hyst, hg_supp y hyst]
      rw [h1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hslt.le,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL_pos.le]
      simpa only [L, add_zero, add_sub_cancel] using
        (intervalIntegral.integral_comp_add_left g s (a := 0) (b := t - s)).symm
    have h_lhs_shift := hshift_eq (fun y => (Real.exp (lam * (y - s)) * H y) * deriv η₀ (y - s))
      fun y hy => by rw [(h_supp_sub y hy).1, mul_zero]
    have h_rhs_shift := hshift_eq (fun y => r y * η y)
      fun y hy => by dsimp only [η]; rw [(h_supp_sub y hy).2, mul_zero, mul_zero]
    rw [h_lhs_eq, h_lhs_shift] at h_tested
    rw [h_rhs_shift] at h_tested
    have hL_congr : (∫ τ in Ioo 0 L, (Real.exp (lam * (s + τ - s)) * H (s + τ)) * deriv η₀ (s + τ - s)) =
        ∫ τ in Ioo 0 L, C_tilde τ * deriv η₀ τ :=
      setIntegral_congr_fun measurableSet_Ioo fun τ _ => by dsimp only [C_tilde]; ring_nf
    have hR_congr : (∫ τ in Ioo 0 L, r (s + τ) * η (s + τ)) = ∫ τ in Ioo 0 L, f_tilde τ * η₀ τ :=
      setIntegral_congr_fun measurableSet_Ioo fun τ _ => by dsimp only [f_tilde, η]; ring_nf
    rwa [hL_congr, hR_congr] at h_tested
  have h_comp := integrated_comparison_of_distributional hL_pos hC_cont hf_tilde_int hdist_tilde
  change Real.exp (lam * L) * H (s + L) - Real.exp (lam * 0) * H (s + 0) ≤
    ∫ τ in Ioo 0 L, Real.exp (lam * τ) * r (s + τ) at h_comp
  have hsL : s + L = t := by dsimp only [L]; ring
  rw [hsL, mul_zero, Real.exp_zero, one_mul, add_zero] at h_comp
  have hmul := mul_le_mul_of_nonneg_left h_comp (Real.exp_pos (-lam * L)).le
  have hexp_cancel : Real.exp (-lam * L) * (Real.exp (lam * L) * H t - H s) =
      H t - Real.exp (-lam * L) * H s := by
    rw [mul_sub, ← mul_assoc, ← Real.exp_add, show -lam * L + lam * L = 0 by ring, Real.exp_zero, one_mul]
  have hrhs_shift : Real.exp (-lam * L) * (∫ τ in Ioo 0 L, Real.exp (lam * τ) * r (s + τ)) =
      ∫ u in s..t, Real.exp (-lam * (t - u)) * r u := by
    rw [← integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL_pos.le]
    have hrew : (fun τ => Real.exp (-lam * L) * (Real.exp (lam * τ) * r (s + τ))) =
        fun τ => Real.exp (-lam * (t - (s + τ))) * r (s + τ) := funext fun τ => by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; dsimp only [L]; ring
    rw [hrew]
    simpa only [L, add_zero, add_sub_cancel] using
      intervalIntegral.integral_comp_add_left (fun u => Real.exp (-lam * (t - u)) * r u) s (a := 0) (b := L)
  rw [hexp_cancel, hrhs_shift] at hmul
  dsimp only [L] at hmul
  linarith

end DefinitionsAndDistributionalDecay

section WeakLangevinBridge

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

private noncomputable def sliceTest {Ω : Opens Z} (Θ : 𝓓(Ω, ℝ)) (t : ℝ) : 𝓓((⊤ : Opens P), ℝ) where
  toFun z := Θ (t, z)
  contDiff' := Θ.contDiff.comp (contDiff_const.prodMk contDiff_id)
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (Θ.hasCompactSupport.isCompact.image continuous_snd) fun z hz => ?_
    exact ⟨(t, z), subset_tsupport _ hz, rfl⟩
  tsupport_subset' := subset_univ _

private lemma fderiv_sliceTest_apply {Ω : Opens Z} (Θ : 𝓓(Ω, ℝ)) (t : ℝ) (z w : P) :
    fderiv ℝ (sliceTest Θ t) z w = fderiv ℝ Θ (t, z) (0, w) := by
  have hs : HasFDerivAt (fun y : P => (t, y)) (ContinuousLinearMap.inr ℝ ℝ P) z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  have hc := ((Θ.contDiff.differentiable (by simp) (t, z)).hasFDerivAt).comp z hs
  change HasFDerivAt (sliceTest Θ t) ((fderiv ℝ Θ (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ P)) z at hc
  rw [hc.fderiv]
  rfl

private lemma coe_nnnorm_sq_eq_ofReal {E : Type*} [NormedAddCommGroup E] (v : E) :
    (‖v‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
  change ((‖v‖₊ : ℝ≥0∞) ^ 2) = ENNReal.ofReal ((‖v‖₊ : ℝ) ^ 2)
  rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _) 2, ENNReal.ofReal_coe_nnreal]

private lemma integrable_of_compactSupport_continuous_mul
    {τ : Measure ℝ} [IsFiniteMeasure τ]
    {ρ : Z → ℝ} (hρ_int : Integrable ρ (τ.prod volume))
    {g : Z → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Integrable (fun p : Z => ρ p * g p) (τ.prod volume) := by
  obtain ⟨M, hM⟩ := hg_supp.exists_bound_of_continuous hg_cont
  refine (hρ_int.norm.const_mul (max M 0)).mono' ?_ ?_
  · exact hρ_int.aestronglyMeasurable.mul hg_cont.aestronglyMeasurable
  · filter_upwards with p
    rw [norm_mul, mul_comm (max M 0) _]
    exact mul_le_mul_of_nonneg_left ((hM p).trans (le_max_left _ _)) (norm_nonneg _)

/-- **Weak controlled Langevin PDE ↔ controlled continuity equation**:
For a narrowly continuous Gibbs curve `ν_t = g_t μ` with finite Fisher information and a
measurable velocity control `u` of finite kinetic energy, setting `W_ctrl = f • u - (γ * 2 √f) • H`
(using the joint weak gradient `H` of `√f` from `narrow_curve_fisher_joint_gradient`) gives
finite action, local integrability of the phase current `J_curr W_ctrl`, and an exact
identity between testing `J_curr W_ctrl` and testing the weak controlled Langevin PDE. -/
theorem weak_langevin_pde_iff_controlled_current
    {T : ℝ} (hT : 0 ≤ T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume) (γ : ℝ)
    (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
    (hg0 : ∀ s, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g s z)
    (hmass : ∀ s, (∫ z, g s z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    (hν : ∀ s, (ν s : Measure P) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity (fun z => ENNReal.ofReal (g s z)))
    (hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
      (hg0 (projIcc 0 T hT t)) (hmass (projIcc 0 T hT t))
      ∂volume.restrict (Ioo 0 T)) < ⊤)
    (u : Z → V) (hu_meas : Measurable u)
    (hu_ctrl : (∫⁻ t, ∫⁻ z,
      ENNReal.ofReal (g (projIcc 0 T hT t) z * ‖u (t, z)‖ ^ 2)
        ∂(gibbsMeasure volume U hZ).prod (stdGaussian V) ∂volume.restrict (Ioo 0 T)) < ⊤) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let κ := probabilityCurveKernel hT ν
    let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : Z → ℝ := fun p => w p.2 * f p
    let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    let J_curr : (Z → V) → Z → Z := fun W p =>
      (ρ p, (ρ p • p.2.2, -ρ p • gradient U p.2.1 + w p.2 • W p))
    ∃ H : Z → V, StronglyMeasurable H ∧
      MemLp H 2 ((volume.restrict (Ioo 0 T)).prod μ) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
          (fun z => Real.sqrt (f (t, z))) (fun z => H (t, z))) ∧
      (4 : ℝ≥0∞) * (∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2) ∂(volume.restrict (Ioo 0 T)).prod μ) =
        ∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
          (hg0 (projIcc 0 T hT t)) (hmass (projIcc 0 T hT t)) ∂volume.restrict (Ioo 0 T) ∧
      let W_ctrl : Z → V := fun p => f p • u p - (γ * (2 * Real.sqrt (f p))) • H p
      Measurable W_ctrl ∧
      (∫⁻ t, ∫⁻ z, (‖W_ctrl (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (g (projIcc 0 T hT t) z)
        ∂μ ∂volume.restrict (Ioo 0 T)) < ⊤ ∧
      LocallyIntegrableOn (J_curr W_ctrl) Ω volume ∧
      (∀ φ : 𝓓(Ω, ℝ),
        IntegrableOn (fun p => ρ p *
          (fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1 + u p)) +
            γ * (velocityLaplacian φ p - fderiv ℝ φ p (0, (0, p.2.2))))) Ω volume ∧
        (∫ p in Ω, fderiv ℝ φ p (J_curr W_ctrl p)) =
          ∫ p in Ω, ρ p *
            (fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1 + u p)) +
              γ * (velocityLaplacian φ p - fderiv ℝ φ p (0, (0, p.2.2))))) ∧
      ((∀ φ : 𝓓(Ω, ℝ),
          (∫ p in Ω, ρ p *
            (fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1 + u p)) +
              γ * (velocityLaplacian φ p - fderiv ℝ φ p (0, (0, p.2.2))))) = 0) ↔
        ∀ φ : 𝓓(Ω, ℝ), (∫ p in Ω, fderiv ℝ φ p (J_curr W_ctrl p)) = 0) := by
  intro μ κ f w ρ Ω J_curr
  let τ : Measure ℝ := volume.restrict (Ioo 0 T)
  have : IsFiniteMeasure τ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hrn := narrow_curve_joint_density hT ν μ g hg0 hmass hν
  change Measurable f ∧ (∀ p, 0 ≤ f p) ∧
    (∀ t, Integrable (fun z => f (t, z)) μ ∧ (∫ z, f (t, z) ∂μ) = 1 ∧
      μ.withDensity (fun z => ENNReal.ofReal (f (t, z))) = κ t) ∧
    ∀ s : Icc 0 T, (fun z => f (s.1, z)) =ᵐ[μ] g s at hrn
  have hdensity := narrow_gibbs_curve_joint_lebesgue_density hT τ U hU hZ ν g hg0 hmass hν
  have hρ_meas : Measurable ρ := hdensity.1
  have hρ_nn : ∀ p, 0 ≤ ρ p := hdensity.2.1
  have hρ_int : Integrable ρ (τ.prod volume) := hdensity.2.2.2.2.1
  have hw : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hw0 : ∀ z, 0 < w z := gibbs_phase_density_pos U hZ
  have hμeq : μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hback : volume ≪ μ := by
    rw [hμeq]
    exact withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hw0 z)).ne')
  have hagree (t : ℝ) : (fun z => f (t, z)) =ᵐ[μ] g (projIcc 0 T hT t) := by
    apply kernel_density_ae_eq_of_withDensity κ μ t
      (integrable_of_integral_eq_one (hmass (projIcc 0 T hT t))).aemeasurable
      (hg0 (projIcc 0 T hT t))
    exact hν (projIcc 0 T hT t)
  obtain ⟨H, hH_sm, hH_mem, hH_wg, hH_en⟩ :=
    narrow_curve_fisher_joint_gradient hT τ U hU hZ ν g hg0 hmass hν hFisher
  have hH_wg' : ∀ᵐ t ∂τ, HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
      (fun z => Real.sqrt (f (t, z))) (fun z => H (t, z)) := by
    have hback_ae (t : ℝ) : (fun z => f (t, z)) =ᵐ[volume] g (projIcc 0 T hT t) :=
      hback.ae_le (hagree t)
    filter_upwards [hH_wg] with t ht
    refine ht.congr_ae ?_ Filter.EventuallyEq.rfl
    rw [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [hback_ae t] with z hz
    exact (congrArg Real.sqrt hz).symm
  refine ⟨H, hH_sm, hH_mem, hH_wg', hH_en, ?_⟩
  let W_u : Z → V := fun p => f p • u p
  let W_H : Z → V := fun p => (2 * Real.sqrt (f p)) • H p
  let W_ctrl : Z → V := fun p => W_u p - γ • W_H p
  have hW_ctrl_eq : W_ctrl = fun p => f p • u p - (γ * (2 * Real.sqrt (f p))) • H p := by
    funext p; dsimp only [W_ctrl, W_u, W_H]; rw [smul_smul]
  have hW_u_meas : Measurable W_u := hrn.1.smul hu_meas
  have hW_H_meas : Measurable W_H := (measurable_const.mul hrn.1.sqrt).smul hH_sm.measurable
  have hW_ctrl_meas : Measurable W_ctrl := hW_u_meas.sub (hW_H_meas.const_smul γ)
  have h_act_u_pt (p : Z) :
      (‖W_u p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f p) = ENNReal.ofReal (f p * ‖u p‖ ^ 2) := by
    have hf0 := hrn.2.1 p
    rcases eq_or_lt_of_le hf0 with h0 | hpos
    · simp [W_u, ← h0]
    · rw [coe_nnnorm_sq_eq_ofReal, norm_smul, Real.norm_of_nonneg hf0, mul_pow,
        show f p ^ 2 * ‖u p‖ ^ 2 = (f p * ‖u p‖ ^ 2) * f p by ring,
        ENNReal.ofReal_mul (mul_nonneg hf0 (sq_nonneg _)), ← mul_div_assoc',
        ENNReal.div_self (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, mul_one]
  have h_act_H_pt (p : Z) :
      (‖W_H p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f p) ≤ (4 : ℝ≥0∞) * ENNReal.ofReal (‖H p‖ ^ 2) := by
    have hf0 := hrn.2.1 p
    rcases eq_or_lt_of_le hf0 with h0 | hpos
    · simp [W_H, ← h0]
    · rw [coe_nnnorm_sq_eq_ofReal, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        mul_pow, Real.sq_sqrt hf0,
        show (2 : ℝ) ^ 2 * f p * ‖H p‖ ^ 2 = (4 * ‖H p‖ ^ 2) * f p by ring,
        ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sq_nonneg _)), ← mul_div_assoc',
        ENNReal.div_self (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, mul_one,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have h_act_u : (∫⁻ t, ∫⁻ z, (‖W_u (t, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ ∂τ) < ⊤ := by
    have heq : (∫⁻ t, ∫⁻ z, (‖W_u (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ ∂τ) =
        ∫⁻ t, ∫⁻ z, ENNReal.ofReal (g (projIcc 0 T hT t) z * ‖u (t, z)‖ ^ 2) ∂μ ∂τ := by
      refine lintegral_congr fun t => lintegral_congr_ae ?_
      filter_upwards [hagree t] with z hz
      rw [← hz, h_act_u_pt (t, z)]
    rw [heq]; exact hu_ctrl
  have h_act_H : (∫⁻ t, ∫⁻ z, (‖W_H (t, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ ∂τ) < ⊤ := by
    have hle : (∫⁻ t, ∫⁻ z, (‖W_H (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ ∂τ) ≤
        (4 : ℝ≥0∞) * ∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2) ∂(τ.prod μ) := by
      have hm0 : Measurable (fun p : Z => ENNReal.ofReal (‖H p‖ ^ 2)) :=
        (hH_sm.measurable.norm.pow_const 2).ennreal_ofReal
      have hm : Measurable (fun p : Z => (4 : ℝ≥0∞) * ENNReal.ofReal (‖H p‖ ^ 2)) :=
        measurable_const.mul hm0
      rw [← lintegral_const_mul _ hm0, lintegral_prod _ hm.aemeasurable]
      refine lintegral_mono fun t => lintegral_mono_ae ?_
      filter_upwards [hagree t] with z hz
      rw [← hz]
      exact h_act_H_pt (t, z)
    exact hle.trans_lt (hH_en.symm ▸ hFisher)
  have h_act_ctrl : (∫⁻ t, ∫⁻ z, (‖W_ctrl (t, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ ∂τ) < ⊤ := by
    have hpt (p : Z) (r : ℝ≥0∞) :
        (‖W_ctrl p‖₊ : ℝ≥0∞) ^ 2 / r ≤
          2 * ((‖W_u p‖₊ : ℝ≥0∞) ^ 2 / r) +
            2 * ENNReal.ofReal (γ ^ 2) * ((‖W_H p‖₊ : ℝ≥0∞) ^ 2 / r) := by
      rw [coe_nnnorm_sq_eq_ofReal, coe_nnnorm_sq_eq_ofReal, coe_nnnorm_sq_eq_ofReal]
      have hsq : ‖W_ctrl p‖ ^ 2 ≤ 2 * ‖W_u p‖ ^ 2 + 2 * (γ ^ 2 * ‖W_H p‖ ^ 2) := by
        have htri : ‖W_ctrl p‖ ≤ ‖W_u p‖ + |γ| * ‖W_H p‖ := by
          dsimp only [W_ctrl]
          calc
            ‖W_u p - γ • W_H p‖ ≤ ‖W_u p‖ + ‖γ • W_H p‖ := norm_sub_le _ _
            _ = ‖W_u p‖ + |γ| * ‖W_H p‖ := by congr 1; rw [norm_smul, Real.norm_eq_abs]
        have h1 : (‖W_u p‖ + |γ| * ‖W_H p‖) ^ 2 ≤ 2 * ‖W_u p‖ ^ 2 + 2 * (γ ^ 2 * ‖W_H p‖ ^ 2) := by
          nlinarith [sq_nonneg (‖W_u p‖ - |γ| * ‖W_H p‖), sq_abs γ]
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans h1
      have h_enn : ENNReal.ofReal (‖W_ctrl p‖ ^ 2) ≤
          2 * ENNReal.ofReal (‖W_u p‖ ^ 2) + 2 * ENNReal.ofReal (γ ^ 2) * ENNReal.ofReal (‖W_H p‖ ^ 2) := by
        have h21 : (2 : ℝ≥0∞) * ENNReal.ofReal (‖W_u p‖ ^ 2) = ENNReal.ofReal (2 * ‖W_u p‖ ^ 2) := by
          conv_rhs => rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        have h22 : (2 : ℝ≥0∞) * ENNReal.ofReal (γ ^ 2) * ENNReal.ofReal (‖W_H p‖ ^ 2) =
            ENNReal.ofReal (2 * (γ ^ 2 * ‖W_H p‖ ^ 2)) := by
          rw [mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg γ)]
          conv_rhs => rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        rw [h21, h22, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal hsq
      calc
        ENNReal.ofReal (‖W_ctrl p‖ ^ 2) / r
            ≤ (2 * ENNReal.ofReal (‖W_u p‖ ^ 2) +
                2 * ENNReal.ofReal (γ ^ 2) * ENNReal.ofReal (‖W_H p‖ ^ 2)) / r :=
              ENNReal.div_le_div_right h_enn r
        _ = 2 * (ENNReal.ofReal (‖W_u p‖ ^ 2) / r) +
              2 * ENNReal.ofReal (γ ^ 2) * (ENNReal.ofReal (‖W_H p‖ ^ 2) / r) := by
              rw [ENNReal.add_div, ← mul_div_assoc', ← mul_div_assoc']
    have hm_c : Measurable (fun p : Z => (‖W_ctrl p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f p)) :=
      (hW_ctrl_meas.nnNorm.coe_nnreal_ennreal.pow_const 2).div hrn.1.ennreal_ofReal
    have hm_u : Measurable (fun p : Z => (‖W_u p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f p)) :=
      (hW_u_meas.nnNorm.coe_nnreal_ennreal.pow_const 2).div hrn.1.ennreal_ofReal
    have hm_H : Measurable (fun p : Z => (‖W_H p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f p)) :=
      (hW_H_meas.nnNorm.coe_nnreal_ennreal.pow_const 2).div hrn.1.ennreal_ofReal
    have hc_eq : (∫⁻ t, ∫⁻ z, (‖W_ctrl (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ ∂τ) =
        ∫⁻ p, (‖W_ctrl p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f p) ∂(τ.prod μ) := by
      rw [lintegral_prod _ hm_c.aemeasurable]
      refine lintegral_congr fun t => lintegral_congr_ae ?_
      filter_upwards [hagree t] with z hz
      rw [hz]
    have hu_eq : (∫⁻ t, ∫⁻ z, (‖W_u (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ ∂τ) =
        ∫⁻ p, (‖W_u p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f p) ∂(τ.prod μ) := by
      rw [lintegral_prod _ hm_u.aemeasurable]
      refine lintegral_congr fun t => lintegral_congr_ae ?_
      filter_upwards [hagree t] with z hz
      rw [hz]
    have hH_eq : (∫⁻ t, ∫⁻ z, (‖W_H (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ ∂τ) =
        ∫⁻ p, (‖W_H p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f p) ∂(τ.prod μ) := by
      rw [lintegral_prod _ hm_H.aemeasurable]
      refine lintegral_congr fun t => lintegral_congr_ae ?_
      filter_upwards [hagree t] with z hz
      rw [hz]
    have hm1 : Measurable (fun p : Z => 2 * ((‖W_u p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f p))) :=
      measurable_const.mul hm_u
    have h_int_mono : (∫⁻ t, ∫⁻ z, (‖W_ctrl (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ ∂τ) ≤
        2 * (∫⁻ t, ∫⁻ z, (‖W_u (t, z)‖₊ : ℝ≥0∞) ^ 2 /
            ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ ∂τ) +
          (2 * ENNReal.ofReal (γ ^ 2)) * (∫⁻ t, ∫⁻ z, (‖W_H (t, z)‖₊ : ℝ≥0∞) ^ 2 /
            ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ ∂τ) := by
      rw [hc_eq, hu_eq, hH_eq]
      calc
        (∫⁻ p, (‖W_ctrl p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f p) ∂(τ.prod μ))
            ≤ ∫⁻ p, (2 * ((‖W_u p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f p)) +
                2 * ENNReal.ofReal (γ ^ 2) * ((‖W_H p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f p))) ∂(τ.prod μ) :=
              lintegral_mono fun p => hpt p _
        _ = (∫⁻ p, 2 * ((‖W_u p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f p)) ∂(τ.prod μ)) +
              ∫⁻ p, 2 * ENNReal.ofReal (γ ^ 2) * ((‖W_H p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f p)) ∂(τ.prod μ) :=
              lintegral_add_left hm1 _
        _ = _ := by
              rw [lintegral_const_mul _ hm_u, lintegral_const_mul _ hm_H]
    exact h_int_mono.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) h_act_u,
       ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) h_act_H⟩)
  have hcur_u := narrow_gibbs_curve_ordinary_current_of_source hT τ U hU hZ ν g hg0 hmass hν
    W_u hW_u_meas h_act_u
  have hcur_H := narrow_gibbs_curve_ordinary_current_of_source hT τ U hU hZ ν g hg0 hmass hν
    W_H hW_H_meas h_act_H
  have hcur_ctrl := narrow_gibbs_curve_ordinary_current_of_source hT τ U hU hZ ν g hg0 hmass hν
    W_ctrl hW_ctrl_meas h_act_ctrl
  have hΩ_vol : volume.restrict (Ω : Set Z) = τ.prod volume := by
    change (volume.prod volume).restrict (Ioo 0 T ×ˢ (univ : Set P)) = (volume.restrict (Ioo 0 T)).prod volume
    rw [Measure.restrict_prod_eq_prod_univ]
  have hFu_int : Integrable (fun p => ρ p • u p) (τ.prod volume) := by
    refine hcur_u.2.1.congr (Eventually.of_forall fun p => ?_)
    dsimp only [W_u]
    rw [smul_smul, show ρ p = w p.2 * f p from rfl]
  have hSH_int : Integrable (fun p => (2 * w p.2 * Real.sqrt (f p)) • H p) (τ.prod volume) := by
    refine hcur_H.2.1.congr (Eventually.of_forall fun p => ?_)
    dsimp only [W_H]
    rw [smul_smul, show 2 * w p.2 * Real.sqrt (f p) = w p.2 * (2 * Real.sqrt (f p)) by ring]
  have hFctrl_int : Integrable (fun p => w p.2 • W_ctrl p) (τ.prod volume) :=
    hcur_ctrl.2.1
  have hloc : LocallyIntegrableOn (J_curr W_ctrl) Ω volume := by
    rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
    intro K hK_sub hK_comp
    have hK_le : volume.restrict K ≤ τ.prod volume := by
      rw [← hΩ_vol]
      exact Measure.restrict_mono hK_sub le_rfl
    have hρK : IntegrableOn ρ K volume := hρ_int.mono_measure hK_le
    have hFK : IntegrableOn (fun p => w p.2 • W_ctrl p) K volume := hFctrl_int.mono_measure hK_le
    have hgradU_cont : Continuous (gradient U) :=
      (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hU.continuous_fderiv (by simp))
    obtain ⟨Mv, hMv⟩ := (hK_comp.image continuous_snd.snd).bddAbove_image continuous_norm.continuousOn
    obtain ⟨Mg, hMg⟩ := (hK_comp.image (hgradU_cont.comp continuous_snd.fst)).bddAbove_image
      continuous_norm.continuousOn
    have hvK : IntegrableOn (fun p : Z => ρ p • p.2.2) K volume := by
      refine (hρK.norm.const_mul (max Mv 0)).mono' ?_ ?_
      · exact hρK.aestronglyMeasurable.smul continuous_snd.snd.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hK_comp.measurableSet] with p hpK
        rw [norm_smul, Real.norm_of_nonneg (hρ_nn p), mul_comm]
        exact mul_le_mul_of_nonneg_right ((hMv ⟨p.2.2, ⟨p, hpK, rfl⟩, rfl⟩).trans (le_max_left _ _))
          (hρ_nn p)
    have hgK : IntegrableOn (fun p : Z => -ρ p • gradient U p.2.1) K volume := by
      refine (hρK.norm.const_mul (max Mg 0)).mono' ?_ ?_
      · exact hρK.aestronglyMeasurable.neg.smul (hgradU_cont.comp continuous_snd.fst).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hK_comp.measurableSet] with p hpK
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hρ_nn p),
          Real.norm_of_nonneg (hρ_nn p), mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((hMg ⟨gradient U p.2.1, ⟨p, hpK, rfl⟩, rfl⟩).trans (le_max_left _ _)) (hρ_nn p)
    exact hρK.prodMk (hvK.prodMk (hgK.add hFK))
  have h_ident : ∀ φ : 𝓓(Ω, ℝ),
      IntegrableOn (fun p => ρ p *
        (fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1 + u p)) +
          γ * (velocityLaplacian φ p - fderiv ℝ φ p (0, (0, p.2.2))))) Ω volume ∧
      (∫ p in Ω, fderiv ℝ φ p (J_curr W_ctrl p)) =
        ∫ p in Ω, ρ p *
          (fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1 + u p)) +
            γ * (velocityLaplacian φ p - fderiv ℝ φ p (0, (0, p.2.2)))) := by
    intro φ
    have hgradU_cont : Continuous (gradient U) :=
      (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hU.continuous_fderiv (by simp))
    have hφ_fderiv_cont : Continuous (fderiv ℝ (φ : Z → ℝ)) :=
      φ.contDiff.continuous_fderiv (by simp)
    have hφ_fderiv_supp : HasCompactSupport (fderiv ℝ (φ : Z → ℝ)) := φ.hasCompactSupport.fderiv (𝕜 := ℝ)
    have h1_cont : Continuous (fun p : Z => fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1))) :=
      hφ_fderiv_cont.clm_apply (continuous_const.prodMk (continuous_snd.snd.prodMk (hgradU_cont.comp continuous_snd.fst).neg))
    have h1_supp : HasCompactSupport (fun p : Z => fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1))) :=
      HasCompactSupport.of_support_subset_isCompact hφ_fderiv_supp.isCompact fun p hp => by
        by_contra hnt
        have h0 : fderiv ℝ (φ : Z → ℝ) p = 0 := image_eq_zero_of_notMem_tsupport hnt
        exact hp (by simp [h0])
    have h2_cont : Continuous (velocityLaplacian (φ : Z → ℝ)) := by
      have heq : (velocityLaplacian (φ : Z → ℝ)) =
          ∑ i : Fin d, fun q : Z =>
            fderiv ℝ (fun q' : Z => fderiv ℝ (φ : Z → ℝ) q' (0, (0, EuclideanSpace.single i (1 : ℝ)))) q
              (0, (0, EuclideanSpace.single i (1 : ℝ))) := by
        funext q; unfold velocityLaplacian; simp [Finset.sum_apply]
      rw [heq]
      refine Finset.sum_induction _ (fun (fn : Z → ℝ) => Continuous fn)
        (fun _ _ ha hb => ha.add hb) continuous_const fun i _ => ?_
      have hsub : ContDiff ℝ ∞ (fun q : Z => fderiv ℝ (φ : Z → ℝ) q (0, (0, EuclideanSpace.single i (1 : ℝ)))) :=
        (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
      exact (hsub.continuous_fderiv (by simp)).clm_apply continuous_const
    have h2_supp : HasCompactSupport (velocityLaplacian (φ : Z → ℝ)) :=
      HasCompactSupport.of_support_subset_isCompact hφ_fderiv_supp.isCompact fun p hp => by
        by_contra hnt
        have hev : fderiv ℝ (φ : Z → ℝ) =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnt
        have hsum0 : velocityLaplacian (φ : Z → ℝ) p = 0 := by
          unfold velocityLaplacian
          refine Finset.sum_eq_zero fun i _ => ?_
          have hfev : (fun q : Z => fderiv ℝ (φ : Z → ℝ) q (0, (0, EuclideanSpace.single i (1 : ℝ)))) =ᶠ[𝓝 p] 0 :=
            hev.mono fun q hq => by simp [hq]
          simp [hfev.fderiv_eq]
        exact hp hsum0
    have h3_cont : Continuous (fun p : Z => fderiv ℝ φ p (0, (0, p.2.2))) :=
      hφ_fderiv_cont.clm_apply (continuous_const.prodMk (continuous_const.prodMk continuous_snd.snd))
    have h3_supp : HasCompactSupport (fun p : Z => fderiv ℝ φ p (0, (0, p.2.2))) :=
      HasCompactSupport.of_support_subset_isCompact hφ_fderiv_supp.isCompact fun p hp => by
        by_contra hnt
        have h0 : fderiv ℝ (φ : Z → ℝ) p = 0 := image_eq_zero_of_notMem_tsupport hnt
        exact hp (by simp [h0])
    have hi1 : Integrable (fun p : Z => ρ p * fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1))) (τ.prod volume) :=
      integrable_of_compactSupport_continuous_mul hρ_int h1_cont h1_supp
    have hi2' : Integrable (fun p : Z => ρ p * (velocityLaplacian φ p - fderiv ℝ φ p (0, (0, p.2.2))))
        (τ.prod volume) :=
      integrable_of_compactSupport_continuous_mul hρ_int (h2_cont.sub h3_cont) (h2_supp.sub h3_supp)
    have hi2 : Integrable (fun p : Z => γ * (ρ p * (velocityLaplacian φ p - fderiv ℝ φ p (0, (0, p.2.2)))))
        (τ.prod volume) := hi2'.const_mul γ
    obtain ⟨M_φ, hM_φ⟩ := hφ_fderiv_supp.exists_bound_of_continuous hφ_fderiv_cont
    have hclm_bd {F_v : Z → V} (hF_meas : Measurable F_v) (hF_int : Integrable F_v (τ.prod volume)) :
        Integrable (fun p : Z => fderiv ℝ φ p (0, (0, F_v p))) (τ.prod volume) := by
      have hm : Measurable (fun p : Z => fderiv ℝ φ p (0, (0, F_v p))) :=
        (continuous_fst.clm_apply continuous_snd).measurable.comp
          (hφ_fderiv_cont.measurable.prodMk (measurable_const.prodMk (measurable_const.prodMk hF_meas)))
      refine (hF_int.norm.const_mul (max M_φ 0)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs]
      calc
        |fderiv ℝ (φ : Z → ℝ) p (0, (0, F_v p))|
            ≤ ‖fderiv ℝ (φ : Z → ℝ) p‖ * ‖((0 : ℝ), ((0 : V), F_v p))‖ :=
              (fderiv ℝ (φ : Z → ℝ) p).le_opNorm _
        _ ≤ (max M_φ 0) * ‖F_v p‖ := by
              have hpn : ‖((0 : ℝ), ((0 : V), F_v p))‖ = ‖F_v p‖ := by
                simp [Prod.norm_def]
              rw [hpn]
              exact mul_le_mul_of_nonneg_right ((hM_φ p).trans (le_max_left _ _)) (norm_nonneg _)
    have hFu_meas : Measurable (fun p : Z => ρ p • u p) := hρ_meas.smul hu_meas
    have hSH_meas : Measurable (fun p : Z => (2 * w p.2 * Real.sqrt (f p)) • H p) :=
      ((measurable_const.mul (hw.measurable.comp measurable_snd)).mul hrn.1.sqrt).smul hH_sm.measurable
    have hi_u : Integrable (fun p : Z => fderiv ℝ φ p (0, (0, ρ p • u p))) (τ.prod volume) :=
      hclm_bd hFu_meas hFu_int
    have hi_S : Integrable (fun p : Z => fderiv ℝ φ p (0, (0, (2 * w p.2 * Real.sqrt (f p)) • H p)))
        (τ.prod volume) := hclm_bd hSH_meas hSH_int
    have hi_rhs : Integrable (fun p : Z => ρ p *
        (fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1 + u p)) +
          γ * (velocityLaplacian φ p - fderiv ℝ φ p (0, (0, p.2.2))))) (τ.prod volume) := by
      have hrew : (fun p : Z => ρ p *
          (fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1 + u p)) +
            γ * (velocityLaplacian φ p - fderiv ℝ φ p (0, (0, p.2.2))))) =
          fun p : Z => (ρ p * fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1)) +
            fderiv ℝ φ p (0, (0, ρ p • u p))) +
            γ * (ρ p * (velocityLaplacian φ p - fderiv ℝ φ p (0, (0, p.2.2)))) := by
        funext p
        have hlin : fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1 + u p)) =
            fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1)) + fderiv ℝ φ p (0, (0, u p)) := by
          rw [← map_add]; congr 1; ext <;> simp
        have hsm : fderiv ℝ φ p (0, (0, ρ p • u p)) = ρ p * fderiv ℝ φ p (0, (0, u p)) := by
          rw [show ((0 : ℝ), ((0 : V), ρ p • u p)) = ρ p • ((0 : ℝ), ((0 : V), u p)) by ext <;> simp,
            map_smul, smul_eq_mul]
        rw [hlin, hsm]
        ring
      rw [hrew]
      exact (hi1.add hi_u).add hi2
    refine ⟨by rw [IntegrableOn, hΩ_vol]; exact hi_rhs, ?_⟩
    -- Slice-by-slice score identity on `(2 * w √f) • H`:
    have hscore_int_eq :
        -(γ * ∫ p, fderiv ℝ φ p (0, (0, (2 * w p.2 * Real.sqrt (f p)) • H p)) ∂(τ.prod volume)) =
        ∫ p, γ * (ρ p * (velocityLaplacian φ p - fderiv ℝ φ p (0, (0, p.2.2)))) ∂(τ.prod volume) := by
      rw [integral_const_mul, integral_prod _ hi_S, integral_prod _ hi2']
      have hH_en_lt : (∫⁻ t, 4 * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ ∂τ) < ⊤ := by
        have h1 : (∫⁻ t, 4 * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ ∂τ) =
            (4 : ℝ≥0∞) * ∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2) ∂(τ.prod μ) := by
          have hm0 : Measurable (fun p : Z => ENNReal.ofReal (‖H p‖ ^ 2)) :=
            (hH_sm.measurable.norm.pow_const 2).ennreal_ofReal
          have hm : Measurable (fun p : Z => (4 : ℝ≥0∞) * ENNReal.ofReal (‖H p‖ ^ 2)) :=
            measurable_const.mul hm0
          rw [← lintegral_const_mul _ hm0, lintegral_prod _ hm.aemeasurable]
          exact lintegral_congr fun t => (lintegral_const_mul _
            ((hH_sm.measurable.comp measurable_prodMk_left).norm.pow_const 2).ennreal_ofReal).symm
        rw [h1, hH_en]; exact hFisher
      have hH_aem : AEMeasurable (fun t : ℝ => (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ) τ :=
        (measurable_const.mul ((hH_sm.measurable.norm.pow_const 2).ennreal_ofReal.lintegral_prod_right')).aemeasurable
      have hH_lt_ae := ae_lt_top' hH_aem hH_en_lt.ne
      have hslice_eq : ∀ᵐ t ∂τ,
          -(∫ z : P, fderiv ℝ φ (t, z) (0, (0, (2 * w z * Real.sqrt (f (t, z))) • H (t, z)))) =
            ∫ z : P, ρ (t, z) * (velocityLaplacian φ (t, z) - fderiv ℝ φ (t, z) (0, (0, z.2))) := by
        filter_upwards [hH_wg', hH_lt_ae] with t ht_wg ht_lt
        let S_t : P → V := fun z => (2 * w z * Real.sqrt (f (t, z))) • H (t, z)
        have hws := gibbs_weak_score_and_action U hU hZ ht_wg
          (Eventually.of_forall fun z => hrn.2.1 (t, z)) (hrn.2.2.1 t).2.1 ht_lt.ne
        have hscore_t : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
            (fun z => ρ (t, z)) (fun z => S_t z - ρ (t, z) • z.2) := hws.1
        have hpt_sum (z : P) :
            fderiv ℝ φ (t, z) (0, (0, S_t z)) =
              ∑ i : Fin d, sliceTest (TestFunction.lineDerivCLM ℝ
                ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t z *
                (⟪S_t z - ρ (t, z) • z.2, EuclideanSpace.single i (1 : ℝ)⟫ +
                  ρ (t, z) * ⟪z.2, EuclideanSpace.single i (1 : ℝ)⟫) := by
          have hS_decomp : S_t z =
              ∑ i : Fin d, (⟪S_t z, EuclideanSpace.single i (1 : ℝ)⟫) •
                EuclideanSpace.single i (1 : ℝ) := by
            have h := ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (S_t z)).symm
            simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at h
            refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
            rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
          have heq_f : fderiv ℝ φ (t, z) (0, (0, S_t z)) =
              ∑ i : Fin d, ⟪S_t z, EuclideanSpace.single i (1 : ℝ)⟫ *
                fderiv ℝ φ (t, z) (0, (0, EuclideanSpace.single i (1 : ℝ))) := by
            conv_lhs => rw [hS_decomp]
            have hvec : ((0 : ℝ), ((0 : V), ∑ i : Fin d, ⟪S_t z, EuclideanSpace.single i (1 : ℝ)⟫ •
                EuclideanSpace.single i (1 : ℝ))) =
                ∑ i : Fin d, ⟪S_t z, EuclideanSpace.single i (1 : ℝ)⟫ •
                  ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) := by
              apply Prod.ext
              · simp [Prod.fst_sum]
              · apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
            rw [hvec, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, smul_eq_mul]
          rw [heq_f]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hD : sliceTest (TestFunction.lineDerivCLM ℝ
              ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t z =
              fderiv ℝ φ (t, z) (0, (0, EuclideanSpace.single i (1 : ℝ))) := by
            change ((TestFunction.lineDerivCLM ℝ
              ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) (t, z)) =
              fderiv ℝ φ (t, z) (0, (0, EuclideanSpace.single i (1 : ℝ)))
            rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le φ (by simp)]
          rw [hD, inner_sub_left, real_inner_smul_left (x := z.2)]
          ring
        have hterm1 (i : Fin d) :
            (∫ z : P, sliceTest (TestFunction.lineDerivCLM ℝ
                ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t z *
                ⟪S_t z - ρ (t, z) • z.2, EuclideanSpace.single i (1 : ℝ)⟫) =
              -∫ z : P, ρ (t, z) * fderiv ℝ (fun q : Z =>
                fderiv ℝ φ q (0, (0, EuclideanSpace.single i (1 : ℝ)))) (t, z)
                (0, (0, EuclideanSpace.single i (1 : ℝ))) := by
          let D_i : 𝓓(Ω, ℝ) :=
            TestFunction.lineDerivCLM ℝ ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ
          have hid := hscore_t.2.2 (sliceTest D_i t) (EuclideanSpace.single i (1 : ℝ))
          simp only [Opens.coe_top, Measure.restrict_univ] at hid
          have hf_eq (z : P) :
              fderiv ℝ (sliceTest D_i t) z ((0 : V), EuclideanSpace.single i (1 : ℝ)) =
                fderiv ℝ (fun q : Z => fderiv ℝ φ q (0, (0, EuclideanSpace.single i (1 : ℝ)))) (t, z)
                  (0, (0, EuclideanSpace.single i (1 : ℝ))) := by
            rw [fderiv_sliceTest_apply]
            have hD_eq : (D_i : Z → ℝ) = fun q => fderiv ℝ φ q (0, (0, EuclideanSpace.single i (1 : ℝ))) := by
              funext q
              rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le φ (by simp)]
            exact congrArg (fun fn => fderiv ℝ fn (t, z) (0, (0, EuclideanSpace.single i (1 : ℝ)))) hD_eq
          have heq1 : (∫ z : P, ρ (t, z) * fderiv ℝ (sliceTest D_i t) z (0, EuclideanSpace.single i (1 : ℝ))) =
              ∫ z : P, ρ (t, z) * fderiv ℝ (fun q : Z => fderiv ℝ φ q (0, (0, EuclideanSpace.single i (1 : ℝ))))
                (t, z) (0, (0, EuclideanSpace.single i (1 : ℝ))) :=
            integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [hf_eq z])
          change (∫ z : P, ρ (t, z) * fderiv ℝ (sliceTest D_i t) z ((0 : V), EuclideanSpace.single i (1 : ℝ))) =
            -∫ z : P, sliceTest D_i t z * ⟪S_t z - ρ (t, z) • z.2, EuclideanSpace.single i (1 : ℝ)⟫ at hid
          linarith [hid, heq1]
        have hi_1_int (i : Fin d) :
            Integrable (fun z : P => sliceTest (TestFunction.lineDerivCLM ℝ
                ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t z *
                ⟪S_t z - ρ (t, z) • z.2, EuclideanSpace.single i (1 : ℝ)⟫) volume := by
          rw [← integrableOn_univ, ← Opens.coe_top]
          exact (hscore_t.test_integrable (sliceTest (TestFunction.lineDerivCLM ℝ
            ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t)
            (EuclideanSpace.single i (1 : ℝ))).2
        have hrho_t_int : Integrable (fun z : P => ρ (t, z)) volume := by
          rw [show (fun z : P => ρ (t, z)) = fun z => w z * f (t, z) from rfl]
          have h1 := (hrn.2.2.1 t).1
          rw [hμeq, integrable_withDensity_iff_integrable_smul₀' hw.measurable.ennreal_ofReal.aemeasurable
            (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
          exact h1.congr (Eventually.of_forall fun z => by simp [ENNReal.toReal_ofReal (hw0 z).le, smul_eq_mul])
        have hi_2_int (i : Fin d) :
            Integrable (fun z : P => ρ (t, z) *
              (sliceTest (TestFunction.lineDerivCLM ℝ
                ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t z *
                ⟪z.2, EuclideanSpace.single i (1 : ℝ)⟫)) volume := by
          let D_i : 𝓓(Ω, ℝ) :=
            TestFunction.lineDerivCLM ℝ ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ
          let ψ_b : P → ℝ := fun z => sliceTest D_i t z * ⟪z.2, EuclideanSpace.single i (1 : ℝ)⟫
          have hψ_cont : Continuous ψ_b := (sliceTest D_i t).contDiff.continuous.mul
            (continuous_snd.inner continuous_const)
          have hψ_supp : HasCompactSupport ψ_b := (sliceTest D_i t).hasCompactSupport.mul_right
          obtain ⟨M_i, hMi⟩ := hψ_supp.exists_bound_of_continuous hψ_cont
          refine (hrho_t_int.norm.const_mul (max M_i 0)).mono'
            (hrho_t_int.aestronglyMeasurable.mul hψ_cont.aestronglyMeasurable)
            (Eventually.of_forall fun z => ?_)
          rw [norm_mul, mul_comm (max M_i 0) _]
          exact mul_le_mul_of_nonneg_left ((hMi z).trans (le_max_left _ _)) (norm_nonneg _)
        have hsum_left :
            (∫ z : P, fderiv ℝ φ (t, z) (0, (0, S_t z))) =
              ∑ i : Fin d, ((∫ z : P, sliceTest (TestFunction.lineDerivCLM ℝ
                ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t z *
                ⟪S_t z - ρ (t, z) • z.2, EuclideanSpace.single i (1 : ℝ)⟫) +
                ∫ z : P, ρ (t, z) * (sliceTest (TestFunction.lineDerivCLM ℝ
                  ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t z *
                  ⟪z.2, EuclideanSpace.single i (1 : ℝ)⟫)) := by
          simp_rw [hpt_sum]
          rw [integral_finsetSum _ fun i _ => ?_]
          · refine Finset.sum_congr rfl fun i _ => ?_
            have hrw : (fun z : P => sliceTest (TestFunction.lineDerivCLM ℝ
                  ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t z *
                  (⟪S_t z - ρ (t, z) • z.2, EuclideanSpace.single i (1 : ℝ)⟫ +
                    ρ (t, z) * ⟪z.2, EuclideanSpace.single i (1 : ℝ)⟫)) =
                fun z : P => sliceTest (TestFunction.lineDerivCLM ℝ
                  ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t z *
                  ⟪S_t z - ρ (t, z) • z.2, EuclideanSpace.single i (1 : ℝ)⟫ +
                  ρ (t, z) * (sliceTest (TestFunction.lineDerivCLM ℝ
                    ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t z *
                    ⟪z.2, EuclideanSpace.single i (1 : ℝ)⟫) := funext fun z => by ring
            rw [hrw, integral_add (hi_1_int i) (hi_2_int i)]
          · have hrw : (fun z : P => sliceTest (TestFunction.lineDerivCLM ℝ
                  ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t z *
                  (⟪S_t z - ρ (t, z) • z.2, EuclideanSpace.single i (1 : ℝ)⟫ +
                    ρ (t, z) * ⟪z.2, EuclideanSpace.single i (1 : ℝ)⟫)) =
                fun z : P => sliceTest (TestFunction.lineDerivCLM ℝ
                  ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t z *
                  ⟪S_t z - ρ (t, z) • z.2, EuclideanSpace.single i (1 : ℝ)⟫ +
                  ρ (t, z) * (sliceTest (TestFunction.lineDerivCLM ℝ
                    ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t z *
                    ⟪z.2, EuclideanSpace.single i (1 : ℝ)⟫) := funext fun z => by ring
            rw [hrw]; exact (hi_1_int i).add (hi_2_int i)
        have hsum_v (z : P) :
            (∑ i : Fin d, ρ (t, z) * (sliceTest (TestFunction.lineDerivCLM ℝ
                ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t z *
                ⟪z.2, EuclideanSpace.single i (1 : ℝ)⟫)) =
              ρ (t, z) * fderiv ℝ φ (t, z) (0, (0, z.2)) := by
          have hz_decomp : z.2 = ∑ i : Fin d, ⟪z.2, EuclideanSpace.single i (1 : ℝ)⟫ •
              EuclideanSpace.single i (1 : ℝ) := by
            have h := ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z.2).symm
            simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at h
            refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
            rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
          calc
            ∑ i : Fin d, ρ (t, z) * (sliceTest (TestFunction.lineDerivCLM ℝ
                ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t z *
                ⟪z.2, EuclideanSpace.single i (1 : ℝ)⟫)
                = ρ (t, z) * ∑ i : Fin d, ⟪z.2, EuclideanSpace.single i (1 : ℝ)⟫ *
                    fderiv ℝ φ (t, z) (0, (0, EuclideanSpace.single i (1 : ℝ))) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have hD : sliceTest (TestFunction.lineDerivCLM ℝ
                      ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t z =
                      fderiv ℝ φ (t, z) (0, (0, EuclideanSpace.single i (1 : ℝ))) := by
                    change ((TestFunction.lineDerivCLM ℝ
                      ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) (t, z)) =
                      fderiv ℝ φ (t, z) (0, (0, EuclideanSpace.single i (1 : ℝ)))
                    rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le φ (by simp)]
                  rw [hD]
                  ring
            _ = ρ (t, z) * fderiv ℝ φ (t, z) (0, (0, z.2)) := by
                  congr 1
                  conv_rhs => rw [hz_decomp]
                  have hvec : ((0 : ℝ), ((0 : V), ∑ i : Fin d, ⟪z.2, EuclideanSpace.single i (1 : ℝ)⟫ •
                      EuclideanSpace.single i (1 : ℝ))) =
                      ∑ i : Fin d, ⟪z.2, EuclideanSpace.single i (1 : ℝ)⟫ •
                        ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) := by
                    apply Prod.ext
                    · simp [Prod.fst_sum]
                    · apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
                  rw [hvec, map_sum]
                  refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
        have hsum_lap_int (i : Fin d) :
            Integrable (fun z : P => ρ (t, z) * fderiv ℝ (fun q : Z =>
              fderiv ℝ φ q (0, (0, EuclideanSpace.single i (1 : ℝ)))) (t, z)
              (0, (0, EuclideanSpace.single i (1 : ℝ)))) volume := by
          let vᵢ : Z := ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ)))
          let D_i : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ vᵢ φ
          let D2_i : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ vᵢ D_i
          let ψᵢ : 𝓓((⊤ : Opens P), ℝ) := sliceTest D2_i t
          have hψ_cont : Continuous (ψᵢ : P → ℝ) := ψᵢ.contDiff.continuous
          have hψ_supp : HasCompactSupport (ψᵢ : P → ℝ) := ψᵢ.hasCompactSupport
          obtain ⟨M_i, hMi⟩ := hψ_supp.exists_bound_of_continuous hψ_cont
          have h_eq (z : P) : ψᵢ z = fderiv ℝ (fun q : Z =>
              fderiv ℝ φ q (0, (0, EuclideanSpace.single i (1 : ℝ)))) (t, z)
              (0, (0, EuclideanSpace.single i (1 : ℝ))) := by
            change (D2_i (t, z)) = _
            dsimp only [D2_i]
            rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le D_i (by simp)]
            have hD_eq : (D_i : Z → ℝ) = fun q => fderiv ℝ φ q (0, (0, EuclideanSpace.single i (1 : ℝ))) := by
              funext q
              rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le φ (by simp)]
            exact congrArg (fun fn => fderiv ℝ fn (t, z) vᵢ) hD_eq
          refine (hrho_t_int.norm.const_mul (max M_i 0)).mono' ?_ ?_
          · exact hrho_t_int.aestronglyMeasurable.mul (hψ_cont.congr h_eq).aestronglyMeasurable
          · filter_upwards with z
            rw [norm_mul, ← h_eq z, mul_comm (max M_i 0) _]
            exact mul_le_mul_of_nonneg_left ((hMi z).trans (le_max_left _ _)) (norm_nonneg _)
        have hsum_right :
            (∫ z : P, ρ (t, z) * (velocityLaplacian φ (t, z) - fderiv ℝ φ (t, z) (0, (0, z.2)))) =
              (∑ i : Fin d, ∫ z : P, ρ (t, z) * fderiv ℝ (fun q : Z =>
                fderiv ℝ φ q (0, (0, EuclideanSpace.single i (1 : ℝ)))) (t, z)
                (0, (0, EuclideanSpace.single i (1 : ℝ)))) -
                ∑ i : Fin d, ∫ z : P, ρ (t, z) * (sliceTest (TestFunction.lineDerivCLM ℝ
                  ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t z *
                  ⟪z.2, EuclideanSpace.single i (1 : ℝ)⟫) := by
          have h1 : (∫ z : P, ρ (t, z) * velocityLaplacian φ (t, z)) =
              ∑ i : Fin d, ∫ z : P, ρ (t, z) * fderiv ℝ (fun q : Z =>
                fderiv ℝ φ q (0, (0, EuclideanSpace.single i (1 : ℝ)))) (t, z)
                (0, (0, EuclideanSpace.single i (1 : ℝ))) := by
            have heq : (fun z : P => ρ (t, z) * velocityLaplacian φ (t, z)) =
                fun z : P => ∑ i : Fin d, ρ (t, z) * fderiv ℝ (fun q : Z =>
                  fderiv ℝ φ q (0, (0, EuclideanSpace.single i (1 : ℝ)))) (t, z)
                  (0, (0, EuclideanSpace.single i (1 : ℝ))) := funext fun z => by
              unfold velocityLaplacian; rw [Finset.mul_sum]
            rw [heq, integral_finsetSum _ fun i _ => hsum_lap_int i]
          have h2 : (∫ z : P, ρ (t, z) * fderiv ℝ φ (t, z) (0, (0, z.2))) =
              ∑ i : Fin d, ∫ z : P, ρ (t, z) * (sliceTest (TestFunction.lineDerivCLM ℝ
                ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t z *
                ⟪z.2, EuclideanSpace.single i (1 : ℝ)⟫) := by
            rw [← integral_finsetSum _ fun i _ => hi_2_int i]
            exact integral_congr_ae (Eventually.of_forall fun z => (hsum_v z).symm)
          have hsub_pt : (fun z : P => ρ (t, z) * (velocityLaplacian φ (t, z) - fderiv ℝ φ (t, z) (0, (0, z.2)))) =
              fun z : P => ρ (t, z) * velocityLaplacian φ (t, z) - ρ (t, z) * fderiv ℝ φ (t, z) (0, (0, z.2)) :=
            funext fun z => by ring
          have ha1 : Integrable (fun z : P => ρ (t, z) * velocityLaplacian φ (t, z)) volume := by
            have heq : (fun z : P => ρ (t, z) * velocityLaplacian φ (t, z)) =
                fun z : P => ∑ i : Fin d, ρ (t, z) * fderiv ℝ (fun q : Z =>
                  fderiv ℝ φ q (0, (0, EuclideanSpace.single i (1 : ℝ)))) (t, z)
                  (0, (0, EuclideanSpace.single i (1 : ℝ))) := funext fun z => by
              unfold velocityLaplacian; rw [Finset.mul_sum]
            rw [heq]; exact integrable_finsetSum _ fun i _ => hsum_lap_int i
          have ha2 : Integrable (fun z : P => ρ (t, z) * fderiv ℝ φ (t, z) (0, (0, z.2))) volume := by
            have heq : (fun z : P => ρ (t, z) * fderiv ℝ φ (t, z) (0, (0, z.2))) =
                fun z : P => ∑ i : Fin d, ρ (t, z) * (sliceTest (TestFunction.lineDerivCLM ℝ
                  ((0 : ℝ), ((0 : V), EuclideanSpace.single i (1 : ℝ))) φ) t z *
                  ⟪z.2, EuclideanSpace.single i (1 : ℝ)⟫) := funext fun z => (hsum_v z).symm
            rw [heq]; exact integrable_finsetSum _ fun i _ => hi_2_int i
          rw [hsub_pt, integral_sub ha1 ha2, h1, h2]
        rw [hsum_left, hsum_right]
        simp_rw [hterm1, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        ring
      have hint_eq : -(∫ t, ∫ z : P, fderiv ℝ φ (t, z) (0, (0, (2 * w z * Real.sqrt (f (t, z))) • H (t, z))) ∂volume ∂τ) =
          ∫ t, ∫ z : P, ρ (t, z) * (velocityLaplacian φ (t, z) - fderiv ℝ φ (t, z) (0, (0, z.2))) ∂volume ∂τ := by
        rw [← integral_neg]
        exact integral_congr_ae hslice_eq
      rw [← mul_neg, hint_eq]
    have hi12 : Integrable (fun p : Z =>
        ρ p * fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1)) + fderiv ℝ φ p (0, (0, ρ p • u p)))
        (τ.prod volume) := hi1.add hi_u
    have hsplit_J : (∫ p in Ω, fderiv ℝ φ p (J_curr W_ctrl p)) =
        (∫ p, ρ p * fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1)) +
          fderiv ℝ φ p (0, (0, ρ p • u p)) ∂(τ.prod volume)) -
          γ * ∫ p, fderiv ℝ φ p (0, (0, (2 * w p.2 * Real.sqrt (f p)) • H p)) ∂(τ.prod volume) := by
      have hpt (p : Z) : fderiv ℝ φ p (J_curr W_ctrl p) =
          (ρ p * fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1)) + fderiv ℝ φ p (0, (0, ρ p • u p))) -
            γ * fderiv ℝ φ p (0, (0, (2 * w p.2 * Real.sqrt (f p)) • H p)) := by
        dsimp only [J_curr, W_ctrl, W_u, W_H]
        have hJ_decomp :
            (ρ p, (ρ p • p.2.2, -ρ p • gradient U p.2.1 +
              w p.2 • (f p • u p - γ • ((2 * Real.sqrt (f p)) • H p)))) =
              ρ p • ((1 : ℝ), (p.2.2, -gradient U p.2.1)) +
                ((0 : ℝ), ((0 : V), ρ p • u p)) -
                γ • ((0 : ℝ), ((0 : V), (2 * w p.2 * Real.sqrt (f p)) • H p)) := by
          ext
          · simp [ρ]
          · simp [ρ]
          · simp [smul_sub, smul_smul, ρ]
            ring
        rw [hJ_decomp, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [hΩ_vol]
      simp_rw [hpt]
      rw [integral_sub hi12 (hi_S.const_mul γ), integral_const_mul]
    rw [hsplit_J, sub_eq_add_neg, hscore_int_eq, hΩ_vol]
    have hrew_rhs : (fun p : Z => ρ p *
        (fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1 + u p)) +
          γ * (velocityLaplacian φ p - fderiv ℝ φ p (0, (0, p.2.2))))) =
        fun p : Z => (ρ p * fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1)) +
          fderiv ℝ φ p (0, (0, ρ p • u p))) +
          γ * (ρ p * (velocityLaplacian φ p - fderiv ℝ φ p (0, (0, p.2.2)))) := by
      funext p
      have hlin : fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1 + u p)) =
          fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1)) + fderiv ℝ φ p (0, (0, u p)) := by
        rw [← map_add]; congr 1; ext <;> simp
      have hsm : fderiv ℝ φ p (0, (0, ρ p • u p)) = ρ p * fderiv ℝ φ p (0, (0, u p)) := by
        rw [show ((0 : ℝ), ((0 : V), ρ p • u p)) = ρ p • ((0 : ℝ), ((0 : V), u p)) by ext <;> simp,
          map_smul, smul_eq_mul]
      rw [hlin, hsm]
      ring
    rw [hrew_rhs, integral_add hi12 hi2]
  rw [← hW_ctrl_eq]
  refine ⟨hW_ctrl_meas, h_act_ctrl, hloc, h_ident, ?_⟩
  constructor
  · intro hpde φ
    rw [(h_ident φ).2]
    exact hpde φ
  · intro hj φ
    rw [← (h_ident φ).2]
    exact hj φ

end WeakLangevinBridge

section ModifiedEntropyProposition

variable {d : ℕ}

private lemma heavyBall_chain_dissipation_ae
    {T : ℝ} (hT : 0 ≤ T)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (γ : ℝ) (hγ : 0 < γ)
    (ν : C(Icc 0 T, ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    (g : Icc 0 T → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ)
    (hg0 : ∀ s, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))), 0 ≤ g s z)
    (hmass : ∀ s, (∫ z, g s z ∂(gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) = 1)
    (hν : ∀ s, (ν s : Measure _) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).withDensity
        (fun z => ENNReal.ofReal (g s z)))
    (hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
      (hg0 (projIcc 0 T hT t)) (hmass (projIcc 0 T hT t))
      ∂volume.restrict (Ioo 0 T)) < ⊤)
    (u : (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d))
    (hu_meas : Measurable u)
    (hu_ctrl : (∫⁻ t, ∫⁻ z,
      ENNReal.ofReal (g (projIcc 0 T hT t) z * ‖u (t, z)‖ ^ 2)
        ∂(gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
        ∂volume.restrict (Ioo 0 T)) < ⊤)
    (H : (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d))
    (hH_sm : StronglyMeasurable H)
    (hH_wg : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      HasWeakGradientAlong (⊤ : Opens (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        (fun z => Real.sqrt ((probabilityCurveKernel hT ν).rnDeriv
          (Kernel.const ℝ ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) t z |>.toReal))
        (fun z => H (t, z)))
    (hH_en : (4 : ℝ≥0∞) * (∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2)
      ∂(volume.restrict (Ioo 0 T)).prod
        ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) =
      ∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
        (hg0 (projIcc 0 T hT t)) (hmass (projIcc 0 T hT t)) ∂volume.restrict (Ioo 0 T))
    (G : (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d))
    (hG_wg : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      LocallyIntegrableOn (g (projIcc 0 T hT t)) (↑(⊤ : Opens (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) volume ∧
      LocallyIntegrableOn (fun z => G (t, z)) (↑(⊤ : Opens (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) volume ∧
      ∀ (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))), ℝ)) (v : EuclideanSpace ℝ (Fin d)),
        (∫ z in ↑(⊤ : Opens (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))), g (projIcc 0 T hT t) z * fderiv ℝ φ z (0, v)) =
          -(∫ z in ↑(⊤ : Opens (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))), φ z * inner ℝ (G (t, z)) v))
    (hchain_fib : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Integrable
      (fun z => inner ℝ
        ((((probabilityCurveKernel hT ν).rnDeriv
          (Kernel.const ℝ ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) t z).toReal) •
            u (t, z) -
          (γ * (2 * Real.sqrt (((probabilityCurveKernel hT ν).rnDeriv
            (Kernel.const ℝ ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) t z).toReal))) •
            H (t, z))
        (G (t, z)) / g (projIcc 0 T hT t) z)
      ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
    let κ := probabilityCurveKernel hT ν
    let f : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let W_ctrl : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun p => f p • u p - (γ * (2 * Real.sqrt (f p))) • H p
    let ctrlEnergy : ℝ → ℝ := fun t => ∫ z, f (t, z) * ‖u (t, z)‖ ^ 2 ∂μ
    let H_v_at : ℝ → ℝ := fun t =>
      (klDiv (ν (projIcc 0 T hT t) : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        ((ν (projIcc 0 T hT t) : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).fst.prod
          (stdGaussian (EuclideanSpace ℝ (Fin d))))).toReal
    IntegrableOn ctrlEnergy (Ioo 0 T) volume ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (∫ z, inner ℝ (W_ctrl (t, z)) (G (t, z)) / g (projIcc 0 T hT t) z ∂μ) ≤
          -(3 * γ / 2 : ℝ) * H_v_at t + (1 / γ) * ctrlEnergy t := by
  intro μ κ f W_ctrl ctrlEnergy H_v_at
  let τ : Measure ℝ := volume.restrict (Ioo 0 T)
  have : IsFiniteMeasure τ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hrn := narrow_curve_joint_density hT ν μ g hg0 hmass hν
  change Measurable f ∧ (∀ p, 0 ≤ f p) ∧
    (∀ t, Integrable (fun z => f (t, z)) μ ∧ (∫ z, f (t, z) ∂μ) = 1 ∧
      μ.withDensity (fun z => ENNReal.ofReal (f (t, z))) = κ t) ∧
    ∀ s : Icc 0 T, (fun z => f (s.1, z)) =ᵐ[μ] g s at hrn
  let w : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ := fun z =>
    (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
  have hw : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hw0 : ∀ z, 0 < w z := gibbs_phase_density_pos U hZ
  have hμeq : μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hμac : μ ≪ volume := by
    rw [hμeq]; exact withDensity_absolutelyContinuous _ _
  have hback : volume ≪ μ := by
    rw [hμeq]
    exact withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hw0 z)).ne')
  have hagree (t : ℝ) : (fun z => f (t, z)) =ᵐ[μ] g (projIcc 0 T hT t) := by
    apply kernel_density_ae_eq_of_withDensity κ μ t
      (integrable_of_integral_eq_one (hmass (projIcc 0 T hT t))).aemeasurable
      (hg0 (projIcc 0 T hT t))
    exact hν (projIcc 0 T hT t)
  have hctrl_meas : Measurable (fun p : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      f p * ‖u p‖ ^ 2) :=
    hrn.1.mul (hu_meas.norm.pow_const 2)
  have hctrl_prod_lt : (∫⁻ p, ENNReal.ofReal (f p * ‖u p‖ ^ 2) ∂(τ.prod μ)) < ⊤ := by
    rw [lintegral_prod _ hctrl_meas.ennreal_ofReal.aemeasurable]
    have heq : (∫⁻ t, ∫⁻ z, ENNReal.ofReal (f (t, z) * ‖u (t, z)‖ ^ 2) ∂μ ∂τ) =
        ∫⁻ t, ∫⁻ z, ENNReal.ofReal (g (projIcc 0 T hT t) z * ‖u (t, z)‖ ^ 2) ∂μ ∂τ := by
      refine lintegral_congr fun t => lintegral_congr_ae ?_
      filter_upwards [hagree t] with z hz
      rw [hz]
    rw [heq]; exact hu_ctrl
  have hctrl_prod_int : Integrable (fun p => f p * ‖u p‖ ^ 2) (τ.prod μ) :=
    (lintegral_ofReal_ne_top_iff_integrable hctrl_meas.aestronglyMeasurable
      (Eventually.of_forall fun p => mul_nonneg (hrn.2.1 p) (sq_nonneg _))).mp hctrl_prod_lt.ne
  have hctrlEnergy_int : IntegrableOn ctrlEnergy (Ioo 0 T) volume :=
    hctrl_prod_int.integral_prod_left
  have hctrl_aem : AEMeasurable (fun t : ℝ => ∫⁻ z, ENNReal.ofReal (f (t, z) * ‖u (t, z)‖ ^ 2) ∂μ) τ :=
    (hctrl_meas.ennreal_ofReal.lintegral_prod_right').aemeasurable
  have hctrl_t_lt_ae : ∀ᵐ t ∂τ, (∫⁻ z, ENNReal.ofReal (f (t, z) * ‖u (t, z)‖ ^ 2) ∂μ) < ⊤ := by
    refine ae_lt_top' hctrl_aem ?_
    rw [← lintegral_prod _ hctrl_meas.ennreal_ofReal.aemeasurable]
    exact hctrl_prod_lt.ne
  have hH_en_lt : (∫⁻ t, 4 * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ ∂τ) < ⊤ := by
    have hm0 : Measurable (fun p : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
        ENNReal.ofReal (‖H p‖ ^ 2)) :=
      (hH_sm.measurable.norm.pow_const 2).ennreal_ofReal
    have hm : Measurable (fun p => (4 : ℝ≥0∞) * ENNReal.ofReal (‖H p‖ ^ 2)) :=
      measurable_const.mul hm0
    have heq : (∫⁻ t, 4 * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ ∂τ) =
        (4 : ℝ≥0∞) * ∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2) ∂(τ.prod μ) := by
      rw [← lintegral_const_mul _ hm0, lintegral_prod _ hm.aemeasurable]
      exact lintegral_congr fun t => (lintegral_const_mul _
        ((hH_sm.measurable.comp measurable_prodMk_left).norm.pow_const 2).ennreal_ofReal).symm
    rw [heq, hH_en]; exact hFisher
  have hH_aem : AEMeasurable (fun t : ℝ => (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ) τ :=
    (measurable_const.mul ((hH_sm.measurable.norm.pow_const 2).ennreal_ofReal.lintegral_prod_right')).aemeasurable
  have hH_lt_ae := ae_lt_top' hH_aem hH_en_lt.ne
  refine ⟨hctrlEnergy_int, ?_⟩
  filter_upwards [hH_wg, hH_lt_ae, hG_wg, hchain_fib, hctrl_t_lt_ae] with
    t ht_wg ht_lt ht_G ht_chain hctrl_lt
  have hf_t_meas : Measurable (fun z => f (t, z)) := hrn.1.comp measurable_prodMk_left
  have hf_t_nn : ∀ z, 0 ≤ f (t, z) := fun z => hrn.2.1 (t, z)
  have hf_t_mass : (∫ z, f (t, z) ∂μ) = 1 := (hrn.2.2.1 t).2.1
  have hws := gibbs_weak_score_and_action U hU hZ ht_wg (Eventually.of_forall hf_t_nn) hf_t_mass ht_lt.ne
  have hratio := gibbs_density_ratio_weak_velocity_gradient U hU hZ hws.1
  have hwg_f : HasWeakGradientAlong (⊤ : Opens _)
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
      (fun z => f (t, z)) (fun z => (2 * Real.sqrt (f (t, z))) • H (t, z)) := by
    refine hratio.congr_ae (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · dsimp only
      rw [mul_div_cancel_left₀ _ (hw0 z).ne']
    · dsimp only
      rw [smul_smul, show (w z)⁻¹ * (2 * w z * Real.sqrt (f (t, z))) = 2 * Real.sqrt (f (t, z)) by
        field_simp [(hw0 z).ne']]
  have hwg_g_from_H : HasWeakGradientAlong (⊤ : Opens _)
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
      (g (projIcc 0 T hT t)) (fun z => (2 * Real.sqrt (f (t, z))) • H (t, z)) := by
    refine hwg_f.congr_ae ?_ Filter.EventuallyEq.rfl
    rw [Opens.coe_top, Measure.restrict_univ]
    exact hback.ae_le (hagree t)
  have hwg_g_from_G : HasWeakGradientAlong (⊤ : Opens _)
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
      (g (projIcc 0 T hT t)) (fun z => G (t, z)) := ht_G
  have hG_eq_H : (fun z => G (t, z)) =ᵐ[μ] fun z => (2 * Real.sqrt (f (t, z))) • H (t, z) := by
    have huniq := hwg_g_from_G.unique hwg_g_from_H
    rw [Opens.coe_top, Measure.restrict_univ] at huniq
    exact hμac.ae_le huniq
  have hH_zero : ∀ᵐ z ∂μ, f (t, z) = 0 → H (t, z) = 0 := by
    have hwg_t : HasWeakGradientAlong (⊤ : Opens _)
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        (fun z => Real.sqrt (f (t, z))) (fun z => H (t, z)) := ht_wg
    have hzero_vol := HasWeakGradientAlong.ae_eq_zero_on_zero hwg_t
    filter_upwards [hμac.ae_le hzero_vol] with z hz hfz0
    exact hz (by simp [hfz0])
  have hH_t_sq_lt : (∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have : (4 : ℝ≥0∞) * (⊤ : ℝ≥0∞) = ⊤ := ENNReal.mul_top (by norm_num)
    exact ht_lt.ne (by rw [htop, this])
  have hH_t_sq_int : Integrable (fun z => ‖H (t, z)‖ ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((hH_sm.measurable.comp measurable_prodMk_left).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)).mp hH_t_sq_lt.ne
  have hH_t_mem : MemLp (fun z => H (t, z)) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (hH_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable).mpr
      hH_t_sq_int
  have hlsi := conditional_gaussian_lsi hZ hf_t_meas hf_t_nn hf_t_mass ht_wg hH_t_mem
  have hν_eq : μ.withDensity (fun z => ENNReal.ofReal (f (t, z))) =
      (ν (projIcc 0 T hT t) : Measure _) := (hrn.2.2.1 t).2.2
  have hH_v_le : H_v_at t ≤ 2 * ∫ z, ‖H (t, z)‖ ^ 2 ∂μ := by
    dsimp only [H_v_at]
    dsimp only [μ] at hν_eq
    simpa only [hν_eq] using hlsi.2
  have hctrl_t_int : Integrable (fun z => f (t, z) * ‖u (t, z)‖ ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((hf_t_meas.mul ((hu_meas.comp measurable_prodMk_left).norm.pow_const 2)).aestronglyMeasurable)
      (Eventually.of_forall fun z => mul_nonneg (hf_t_nn z) (sq_nonneg _))).mp hctrl_lt.ne
  have hpt_le : ∀ᵐ z ∂μ,
      inner ℝ (W_ctrl (t, z)) (G (t, z)) / g (projIcc 0 T hT t) z ≤
        (1 / γ) * (f (t, z) * ‖u (t, z)‖ ^ 2) - 3 * γ * ‖H (t, z)‖ ^ 2 := by
    filter_upwards [hagree t, hG_eq_H, hH_zero] with z hz_gf hz_GH hz_zero
    rw [← hz_gf, hz_GH]
    rcases eq_or_lt_of_le (hf_t_nn z) with h0 | hpos
    · have hh0 : H (t, z) = 0 := hz_zero h0.symm
      simp [W_ctrl, ← h0, hh0]
    · have hnum : inner ℝ (W_ctrl (t, z)) ((2 * Real.sqrt (f (t, z))) • H (t, z)) =
          f (t, z) * (2 * Real.sqrt (f (t, z)) * inner ℝ (u (t, z)) (H (t, z)) -
            4 * γ * ‖H (t, z)‖ ^ 2) := by
        dsimp only [W_ctrl]
        rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq]
        have hsqf : Real.sqrt (f (t, z)) * Real.sqrt (f (t, z)) = f (t, z) :=
          Real.mul_self_sqrt (hf_t_nn z)
        calc
          f (t, z) * (2 * Real.sqrt (f (t, z)) * ⟪u (t, z), H (t, z)⟫) -
              γ * (2 * Real.sqrt (f (t, z))) * (2 * Real.sqrt (f (t, z)) * ‖H (t, z)‖ ^ 2)
              = f (t, z) * (2 * Real.sqrt (f (t, z)) * ⟪u (t, z), H (t, z)⟫) -
                  4 * γ * (Real.sqrt (f (t, z)) * Real.sqrt (f (t, z))) * ‖H (t, z)‖ ^ 2 := by ring
          _ = f (t, z) * (2 * Real.sqrt (f (t, z)) * ⟪u (t, z), H (t, z)⟫ -
                4 * γ * ‖H (t, z)‖ ^ 2) := by rw [hsqf]; ring
      rw [hnum, mul_div_cancel_left₀ _ hpos.ne']
      have hyoung : 2 * Real.sqrt (f (t, z)) * inner ℝ (u (t, z)) (H (t, z)) ≤
          (1 / γ) * (f (t, z) * ‖u (t, z)‖ ^ 2) + γ * ‖H (t, z)‖ ^ 2 := by
        have hcs : |inner ℝ (u (t, z)) (H (t, z))| ≤ ‖u (t, z)‖ * ‖H (t, z)‖ :=
          abs_real_inner_le_norm _ _
        have h1 : 2 * Real.sqrt (f (t, z)) * inner ℝ (u (t, z)) (H (t, z)) ≤
            2 * (Real.sqrt (f (t, z)) * ‖u (t, z)‖) * ‖H (t, z)‖ := by
          have h2nn : 0 ≤ 2 * Real.sqrt (f (t, z)) := by positivity
          calc
            2 * Real.sqrt (f (t, z)) * ⟪u (t, z), H (t, z)⟫
                ≤ 2 * Real.sqrt (f (t, z)) * |⟪u (t, z), H (t, z)⟫| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) h2nn
            _ ≤ 2 * Real.sqrt (f (t, z)) * (‖u (t, z)‖ * ‖H (t, z)‖) :=
                  mul_le_mul_of_nonneg_left hcs h2nn
            _ = _ := by ring
        have h2 : 2 * (Real.sqrt (f (t, z)) * ‖u (t, z)‖) * ‖H (t, z)‖ ≤
            (1 / γ) * (f (t, z) * ‖u (t, z)‖ ^ 2) + γ * ‖H (t, z)‖ ^ 2 := by
          have hsq : 0 ≤ (Real.sqrt (1 / γ) * (Real.sqrt (f (t, z)) * ‖u (t, z)‖) -
              Real.sqrt γ * ‖H (t, z)‖) ^ 2 := sq_nonneg _
          have hγsq : Real.sqrt (1 / γ) * Real.sqrt γ = 1 := by
            rw [← Real.sqrt_mul (by positivity), one_div_mul_cancel hγ.ne', Real.sqrt_one]
          rw [sub_sq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (hf_t_nn z), Real.sq_sqrt hγ.le] at hsq
          have hmid : 2 * (Real.sqrt (1 / γ) * (Real.sqrt (f (t, z)) * ‖u (t, z)‖)) *
              (Real.sqrt γ * ‖H (t, z)‖) =
              2 * (Real.sqrt (f (t, z)) * ‖u (t, z)‖) * ‖H (t, z)‖ := by
            calc
              2 * (Real.sqrt (1 / γ) * (Real.sqrt (f (t, z)) * ‖u (t, z)‖)) * (Real.sqrt γ * ‖H (t, z)‖)
                  = 2 * ((Real.sqrt (1 / γ) * Real.sqrt γ) * (Real.sqrt (f (t, z)) * ‖u (t, z)‖)) * ‖H (t, z)‖ := by ring
              _ = 2 * (Real.sqrt (f (t, z)) * ‖u (t, z)‖) * ‖H (t, z)‖ := by rw [hγsq, one_mul]
          linarith
        exact h1.trans h2
      linarith
  change Integrable (fun z => inner ℝ (W_ctrl (t, z)) (G (t, z)) / g (projIcc 0 T hT t) z) μ at ht_chain
  have hrhs_int : Integrable (fun z => (1 / γ) * (f (t, z) * ‖u (t, z)‖ ^ 2) - 3 * γ * ‖H (t, z)‖ ^ 2) μ :=
    (hctrl_t_int.const_mul (1 / γ)).sub (hH_t_sq_int.const_mul (3 * γ))
  have hmono := integral_mono_ae ht_chain hrhs_int hpt_le
  have hrhs_eq : (∫ z, (1 / γ) * (f (t, z) * ‖u (t, z)‖ ^ 2) - 3 * γ * ‖H (t, z)‖ ^ 2 ∂μ) =
      (1 / γ) * (∫ z, f (t, z) * ‖u (t, z)‖ ^ 2 ∂μ) - (3 * γ) * ∫ z, ‖H (t, z)‖ ^ 2 ∂μ := by
    rw [integral_sub (hctrl_t_int.const_mul (1 / γ)) (hH_t_sq_int.const_mul (3 * γ)),
      integral_const_mul, integral_const_mul]
  rw [hrhs_eq] at hmono
  have hHv_bd : -(3 * γ) * ∫ z, ‖H (t, z)‖ ^ 2 ∂μ ≤ -(3 * γ / 2 : ℝ) * H_v_at t := by
    linarith [mul_le_mul_of_nonneg_left hH_v_le (by positivity : 0 ≤ (3 * γ / 2 : ℝ))]
  dsimp only [ctrlEnergy]
  linarith [hmono, hHv_bd]

private lemma heavyBall_ctrl_dissipation_ae
    {T : ℝ} (hT : 0 ≤ T)
    (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (K : ℝ) (hK : 0 < K)
    (γ : ℝ)
    (ν : C(Icc 0 T, ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    (g : Icc 0 T → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ)
    (hg0 : ∀ s, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))), 0 ≤ g s z)
    (hmass : ∀ s, (∫ z, g s z ∂(gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) = 1)
    (hν : ∀ s, (ν s : Measure _) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).withDensity
        (fun z => ENNReal.ofReal (g s z)))
    (u : (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d))
    (hu_meas : Measurable u)
    (hu_ctrl : (∫⁻ t, ∫⁻ z,
      ENNReal.ofReal (g (projIcc 0 T hT t) z * ‖u (t, z)‖ ^ 2)
        ∂(gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
        ∂volume.restrict (Ioo 0 T)) < ⊤)
    (H : (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d))
    (hH_sm : StronglyMeasurable H)
    (hH_wg : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      HasWeakGradientAlong (⊤ : Opens (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        (fun z => Real.sqrt ((probabilityCurveKernel hT ν).rnDeriv
          (Kernel.const ℝ ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) t z |>.toReal))
        (fun z => H (t, z)))
    (hH_en : (4 : ℝ≥0∞) * (∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2)
      ∂(volume.restrict (Ioo 0 T)).prod
        ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) =
      ∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
        (hg0 (projIcc 0 T hT t)) (hmass (projIcc 0 T hT t)) ∂volume.restrict (Ioo 0 T))
    (hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
      (hg0 (projIcc 0 T hT t)) (hmass (projIcc 0 T hT t))
      ∂volume.restrict (Ioo 0 T)) < ⊤)
    (T_opt : Icc 0 T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hT_meas : ∀ t : Icc 0 T, Measurable (T_opt t))
    (hT_opt : ∀ t : Icc 0 T,
      (∫⁻ x : EuclideanSpace ℝ (Fin d), edist x (T_opt t x) ^ (2 : ℝ)
        ∂((ν t).map Prod.fst : Measure _)) =
      transportCost 2 ((ν t).map Prod.fst)
        ⟨gibbsMeasure volume U hZ, isProbabilityMeasure_gibbsMeasure hZ⟩)
    (hT2 : ∀ σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      transportCost 2 σ ⟨gibbsMeasure volume U hZ, isProbabilityMeasure_gibbsMeasure hZ⟩ ≤
        ENNReal.ofReal (2 / K) * klDiv (σ : Measure _) (gibbsMeasure volume U hZ))
    (hkl_all : ∀ t : Icc 0 T,
      klDiv (ν t : Measure _) ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) ≠ ⊤ ∧
      klDiv ((ν t).map Prod.fst : Measure _) (gibbsMeasure volume U hZ) ≠ ⊤) :
    let μ_X := gibbsMeasure volume U hZ
    let μ_X_pm : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := ⟨μ_X, isProbabilityMeasure_gibbsMeasure hZ⟩
    let μ := μ_X.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
    let κ := probabilityCurveKernel hT ν
    let f : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let W_ctrl : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun p => f p • u p - (γ * (2 * Real.sqrt (f p))) • H p
    let ctrlEnergy : ℝ → ℝ := fun t => ∫ z, f (t, z) * ‖u (t, z)‖ ^ 2 ∂μ
    let D_ext : ℝ → ℝ := fun t =>
      (1 / 2 : ℝ) * (transportCost 2 ((ν (projIcc 0 T hT t)).map Prod.fst) μ_X_pm).toReal
    let C_ext : ℝ → ℝ := fun t =>
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ⟪z.2, z.1 - T_opt (projIcc 0 T hT t) z.1⟫ ∂(ν (projIcc 0 T hT t) : Measure _)
    let Ctrl_ext : ℝ → ℝ := fun t =>
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ⟪W_ctrl (t, z), z.1 - T_opt (projIcc 0 T hT t) z.1⟫ ∂μ
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Ctrl_ext t ≤ (K / 2 : ℝ) * D_ext t + (1 / K) * ctrlEnergy t - γ * C_ext t := by
  intro μ_X μ_X_pm μ κ f W_ctrl ctrlEnergy D_ext C_ext Ctrl_ext
  let τ : Measure ℝ := volume.restrict (Ioo 0 T)
  have : IsFiniteMeasure τ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hrn := narrow_curve_joint_density hT ν μ g hg0 hmass hν
  change Measurable f ∧ (∀ p, 0 ≤ f p) ∧
    (∀ t, Integrable (fun z => f (t, z)) μ ∧ (∫ z, f (t, z) ∂μ) = 1 ∧
      μ.withDensity (fun z => ENNReal.ofReal (f (t, z))) = κ t) ∧
    ∀ s : Icc 0 T, (fun z => f (s.1, z)) =ᵐ[μ] g s at hrn
  have hagree (t : ℝ) : (fun z => f (t, z)) =ᵐ[μ] g (projIcc 0 T hT t) := by
    apply kernel_density_ae_eq_of_withDensity κ μ t
      (integrable_of_integral_eq_one (hmass (projIcc 0 T hT t))).aemeasurable
      (hg0 (projIcc 0 T hT t))
    exact hν (projIcc 0 T hT t)
  have hctrl_meas : Measurable (fun p : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      f p * ‖u p‖ ^ 2) :=
    hrn.1.mul (hu_meas.norm.pow_const 2)
  have hctrl_prod_lt : (∫⁻ p, ENNReal.ofReal (f p * ‖u p‖ ^ 2) ∂(τ.prod μ)) < ⊤ := by
    rw [lintegral_prod _ hctrl_meas.ennreal_ofReal.aemeasurable]
    have heq : (∫⁻ t, ∫⁻ z, ENNReal.ofReal (f (t, z) * ‖u (t, z)‖ ^ 2) ∂μ ∂τ) =
        ∫⁻ t, ∫⁻ z, ENNReal.ofReal (g (projIcc 0 T hT t) z * ‖u (t, z)‖ ^ 2) ∂μ ∂τ := by
      refine lintegral_congr fun t => lintegral_congr_ae ?_
      filter_upwards [hagree t] with z hz
      rw [hz]
    rw [heq]; exact hu_ctrl
  have hctrl_aem : AEMeasurable (fun t : ℝ => ∫⁻ z, ENNReal.ofReal (f (t, z) * ‖u (t, z)‖ ^ 2) ∂μ) τ :=
    (hctrl_meas.ennreal_ofReal.lintegral_prod_right').aemeasurable
  have hctrl_t_lt_ae : ∀ᵐ t ∂τ, (∫⁻ z, ENNReal.ofReal (f (t, z) * ‖u (t, z)‖ ^ 2) ∂μ) < ⊤ := by
    refine ae_lt_top' hctrl_aem ?_
    rw [← lintegral_prod _ hctrl_meas.ennreal_ofReal.aemeasurable]
    exact hctrl_prod_lt.ne
  have hH_en_lt : (∫⁻ t, 4 * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ ∂τ) < ⊤ := by
    have hm0 : Measurable (fun p : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
        ENNReal.ofReal (‖H p‖ ^ 2)) :=
      (hH_sm.measurable.norm.pow_const 2).ennreal_ofReal
    have hm : Measurable (fun p => (4 : ℝ≥0∞) * ENNReal.ofReal (‖H p‖ ^ 2)) :=
      measurable_const.mul hm0
    have heq : (∫⁻ t, 4 * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ ∂τ) =
        (4 : ℝ≥0∞) * ∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2) ∂(τ.prod μ) := by
      rw [← lintegral_const_mul _ hm0, lintegral_prod _ hm.aemeasurable]
      exact lintegral_congr fun t => (lintegral_const_mul _
        ((hH_sm.measurable.comp measurable_prodMk_left).norm.pow_const 2).ennreal_ofReal).symm
    rw [heq, hH_en]; exact hFisher
  have hH_aem : AEMeasurable (fun t : ℝ => (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ) τ :=
    (measurable_const.mul ((hH_sm.measurable.norm.pow_const 2).ennreal_ofReal.lintegral_prod_right')).aemeasurable
  have hH_lt_ae := ae_lt_top' hH_aem hH_en_lt.ne
  filter_upwards [hH_wg, hH_lt_ae, hctrl_t_lt_ae] with t ht_wg ht_lt hctrl_lt
  let s := projIcc 0 T hT t
  have hf_t_meas : Measurable (fun z => f (t, z)) := hrn.1.comp measurable_prodMk_left
  have hf_t_nn : ∀ z, 0 ≤ f (t, z) := fun z => hrn.2.1 (t, z)
  have hf_t_mass : (∫ z, f (t, z) ∂μ) = 1 := (hrn.2.2.1 t).2.1
  have hν_eq : μ.withDensity (fun z => ENNReal.ofReal (f (t, z))) = (ν s : Measure _) :=
    (hrn.2.2.1 t).2.2
  have hH_t_sq_lt : (∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have : (4 : ℝ≥0∞) * (⊤ : ℝ≥0∞) = ⊤ := ENNReal.mul_top (by norm_num)
    exact ht_lt.ne (by rw [htop, this])
  have hH_t_sq_int : Integrable (fun z => ‖H (t, z)‖ ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((hH_sm.measurable.comp measurable_prodMk_left).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)).mp hH_t_sq_lt.ne
  have hH_t_mem : MemLp (fun z => H (t, z)) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (hH_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable).mpr
      hH_t_sq_int
  let q_t : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ∫ v, f (t, (x, v)) ∂stdGaussian (EuclideanSpace ℝ (Fin d))
  let ξ_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => x - T_opt s x
  have hξ_meas : Measurable ξ_t := measurable_id.sub (hT_meas s)
  have hmarg := density_marginal_properties hf_t_meas hf_t_nn hf_t_mass
  have hqm : Measurable q_t := hf_t_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hq_fst : ((ν s : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).fst) =
      μ_X.withDensity (fun x => ENNReal.ofReal (q_t x)) := by
    have h1 := hmarg.2.2.2
    rw [hν_eq] at h1
    exact h1
  have hdisp_fst_lint : (∫⁻ x, ENNReal.ofReal (‖ξ_t x‖ ^ 2)
      ∂((ν s : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).fst)) =
      transportCost 2 ((ν s).map Prod.fst) μ_X_pm := by
    have hfst : (((ν s).map Prod.fst : ProbabilityMeasure _) : Measure _) =
        (ν s : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).fst := rfl
    rw [← hfst, ← hT_opt s]
    refine lintegral_congr fun x => ?_
    rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hdisp_fst_lt : (∫⁻ x, ENNReal.ofReal (‖ξ_t x‖ ^ 2)
      ∂((ν s : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).fst)) < ⊤ := by
    rw [hdisp_fst_lint]
    exact (hT2 ((ν s).map Prod.fst)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hkl_all s).2.lt_top)
  have hdisp_fst_int : Integrable (fun x => ‖ξ_t x‖ ^ 2)
      ((ν s : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).fst) :=
    (lintegral_ofReal_ne_top_iff_integrable (hξ_meas.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)).mp hdisp_fst_lt.ne
  have hq_nn : ∀ x, 0 ≤ q_t x := fun x => integral_nonneg fun v => hf_t_nn (x, v)
  have hξ_int : Integrable (fun x => q_t x * ‖ξ_t x‖ ^ 2) μ_X := by
    have hi := hdisp_fst_int
    rw [hq_fst, integrable_withDensity_iff_integrable_smul₀' hqm.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
    refine hi.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hq_nn x)]
  have hdisp_eq_D : (∫ z, f (t, z) * ‖ξ_t z.1‖ ^ 2 ∂μ) = 2 * D_ext t := by
    have hfst_int : (∫ z, f (t, z) * ‖ξ_t z.1‖ ^ 2 ∂μ) = ∫ x, q_t x * ‖ξ_t x‖ ^ 2 ∂μ_X := by
      have hξ_prod_int : Integrable (fun z => f (t, z) * ‖ξ_t z.1‖ ^ 2) μ := by
        have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => ‖ξ_t z.1‖ ^ 2)
            (ν s : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) := by
          have h2 : Integrable (fun x => ‖ξ_t x‖ ^ 2) ((ν s).map Prod.fst : Measure (EuclideanSpace ℝ (Fin d))) :=
            hdisp_fst_int
          exact h2.comp_measurable measurable_fst
        rw [← hν_eq, integrable_withDensity_iff_integrable_smul₀' hf_t_meas.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
        exact h1.congr (Eventually.of_forall fun z => by simp [ENNReal.toReal_ofReal (hf_t_nn z), smul_eq_mul])
      rw [integral_prod _ hξ_prod_int]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change (∫ v, f (t, (x, v)) * ‖ξ_t x‖ ^ 2 ∂stdGaussian _) = _
      rw [integral_mul_const]
    have hwd : (∫ x, q_t x * ‖ξ_t x‖ ^ 2 ∂μ_X) =
        ∫ x, ‖ξ_t x‖ ^ 2 ∂((ν s : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).fst) := by
      rw [hq_fst, integral_withDensity_eq_integral_toReal_smul hqm.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hq_nn x)]
    have hreal : (∫ x, ‖ξ_t x‖ ^ 2
        ∂((ν s : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).fst)) =
        (transportCost 2 ((ν s).map Prod.fst) μ_X_pm).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
        (hξ_meas.norm.pow_const 2).aestronglyMeasurable, hdisp_fst_lint]
    rw [hfst_int, hwd, hreal]
    dsimp only [D_ext, s]; ring
  have hscore_pair := integral_velocity_score_inner_spatial_eq hZ hf_t_meas hf_t_nn hf_t_mass
    ht_wg hH_t_mem hξ_meas.aemeasurable hξ_int
  obtain ⟨hscore_int, hvel_int, hscore_eq⟩ := hscore_pair
  have hctrl_t_int : Integrable (fun z => f (t, z) * ‖u (t, z)‖ ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((hf_t_meas.mul ((hu_meas.comp measurable_prodMk_left).norm.pow_const 2)).aestronglyMeasurable)
      (Eventually.of_forall fun z => mul_nonneg (hf_t_nn z) (sq_nonneg _))).mp hctrl_lt.ne
  have hξ_prod_int : Integrable (fun z => f (t, z) * ‖ξ_t z.1‖ ^ 2) μ := by
    have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => ‖ξ_t z.1‖ ^ 2)
        (ν s : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
      (hdisp_fst_int : Integrable (fun x => ‖ξ_t x‖ ^ 2)
        ((ν s).map Prod.fst : Measure (EuclideanSpace ℝ (Fin d)))).comp_measurable measurable_fst
    rw [← hν_eq, integrable_withDensity_iff_integrable_smul₀' hf_t_meas.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
    exact h1.congr (Eventually.of_forall fun z => by simp [ENNReal.toReal_ofReal (hf_t_nn z), smul_eq_mul])
  have hu_pair_int : Integrable (fun z => f (t, z) * inner ℝ (u (t, z)) (ξ_t z.1)) μ := by
    refine ((hctrl_t_int.const_mul (1 / 2 : ℝ)).add (hξ_prod_int.const_mul (1 / 2 : ℝ))).mono' ?_ ?_
    · exact (hf_t_meas.aestronglyMeasurable.mul
        ((hu_meas.comp measurable_prodMk_left).aestronglyMeasurable.inner
          (hξ_meas.comp measurable_fst).aestronglyMeasurable))
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_t_nn z)]
      have h1 := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (u (t, z)) (ξ_t z.1)) (hf_t_nn z)
      have h2 : f (t, z) * (‖u (t, z)‖ * ‖ξ_t z.1‖) ≤
          (1 / 2 : ℝ) * (f (t, z) * ‖u (t, z)‖ ^ 2) + (1 / 2 : ℝ) * (f (t, z) * ‖ξ_t z.1‖ ^ 2) := by
        nlinarith [sq_nonneg (‖u (t, z)‖ - ‖ξ_t z.1‖), hf_t_nn z]
      exact h1.trans h2
  have hCtrl_split : Ctrl_ext t =
      (∫ z, f (t, z) * inner ℝ (u (t, z)) (ξ_t z.1) ∂μ) -
        γ * ∫ z, inner ℝ ((2 * Real.sqrt (f (t, z))) • H (t, z)) (ξ_t z.1) ∂μ := by
    have hpt (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
        inner ℝ (W_ctrl (t, z)) (ξ_t z.1) =
          f (t, z) * inner ℝ (u (t, z)) (ξ_t z.1) -
            γ * inner ℝ ((2 * Real.sqrt (f (t, z))) • H (t, z)) (ξ_t z.1) := by
      dsimp only [W_ctrl]
      rw [inner_sub_left, real_inner_smul_left,
        show (γ * (2 * Real.sqrt (f (t, z)))) • H (t, z) = γ • ((2 * Real.sqrt (f (t, z))) • H (t, z)) from
          (smul_smul _ _ _).symm,
        real_inner_smul_left]
    dsimp only [Ctrl_ext]
    dsimp only [ξ_t, s] at hpt
    simp_rw [hpt]
    rw [integral_sub hu_pair_int (hscore_int.const_mul γ), integral_const_mul]
  have hC_eq : (∫ z, inner ℝ ((2 * Real.sqrt (f (t, z))) • H (t, z)) (ξ_t z.1) ∂μ) = C_ext t := by
    rw [hscore_eq]
    have hC_def : C_ext t = ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        inner ℝ z.2 (ξ_t z.1) ∂(ν s : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) := rfl
    rw [hC_def, ← hν_eq, integral_withDensity_eq_integral_toReal_smul hf_t_meas.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hf_t_nn z), smul_eq_mul]
  have hu_young : (∫ z, f (t, z) * inner ℝ (u (t, z)) (ξ_t z.1) ∂μ) ≤
      (1 / K) * ctrlEnergy t + (K / 4 : ℝ) * (2 * D_ext t) := by
    rw [← hdisp_eq_D, ← integral_const_mul (1 / K), ← integral_const_mul (K / 4),
      ← integral_add (hctrl_t_int.const_mul _) (hξ_prod_int.const_mul _)]
    refine integral_mono hu_pair_int ((hctrl_t_int.const_mul _).add (hξ_prod_int.const_mul _)) fun z => ?_
    have hcs : f (t, z) * inner ℝ (u (t, z)) (ξ_t z.1) ≤ f (t, z) * (‖u (t, z)‖ * ‖ξ_t z.1‖) :=
      mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)) (hf_t_nn z)
    have hyoung : ‖u (t, z)‖ * ‖ξ_t z.1‖ ≤ (1 / K) * ‖u (t, z)‖ ^ 2 + (K / 4 : ℝ) * ‖ξ_t z.1‖ ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt (1 / K) * ‖u (t, z)‖ - Real.sqrt (K / 4) * ‖ξ_t z.1‖) ^ 2 := sq_nonneg _
      have hKsq : Real.sqrt (1 / K) * Real.sqrt (K / 4) = 1 / 2 := by
        rw [← Real.sqrt_mul (by positivity), show (1 / K) * (K / 4) = (1 / 2) ^ 2 by field_simp [hK.ne']; norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
      have hmid : 2 * (Real.sqrt (1 / K) * ‖u (t, z)‖) * (Real.sqrt (K / 4) * ‖ξ_t z.1‖) =
          ‖u (t, z)‖ * ‖ξ_t z.1‖ := by
        calc
          2 * (Real.sqrt (1 / K) * ‖u (t, z)‖) * (Real.sqrt (K / 4) * ‖ξ_t z.1‖)
              = 2 * (Real.sqrt (1 / K) * Real.sqrt (K / 4)) * (‖u (t, z)‖ * ‖ξ_t z.1‖) := by ring
          _ = ‖u (t, z)‖ * ‖ξ_t z.1‖ := by rw [hKsq]; ring
      linarith
    have hyoung' := mul_le_mul_of_nonneg_left hyoung (hf_t_nn z)
    linarith
  rw [hCtrl_split, hC_eq]
  linarith

/-- **Proposition 6.1** (`prop:heavy-ball`, Controlled modified entropy estimate):
Assume smooth `K`-strong convexity (`K > 0`), fix `γ > 0`, and set `β = c₀ min {γ, K / γ}`
(with universal `c₀ > 0`). For any narrowly continuous curve `ν_t = g_t μ` on `[0, T]`
with `Ent_μ(g₀) < ∞` (`ν₀ ∈ P₂` is derived internally), finite integrated velocity Fisher information, and a
measurable velocity-control field `u` with finite kinetic energy `∫₀ᵀ ∫ g_t |u_t|² dμ dt < ∞`
solving the weak controlled Langevin PDE `(∂_t + L_a) g = γ L_s g + ∇_v*(g u)`:
1. Optimal transport maps `T_opt t` exist from `(ν t).map Prod.fst` to `μ_X`.
2. `H_β(ν_t) := Ent_μ(g_t) + β C_{μ_X}(g_t) + β γ D_{μ_X}(g_t)` is continuous and `BV` on `[0, T]`.
3. `(1 / 2) Ent_μ(g_t) ≤ H_β(ν_t) ≤ 2 Ent_μ(g_t)` (`eq:heavy-ball-equivalence`).
4. In `D'(0, T)`, `d/dt H_β(ν_t) + (β / 2) H_β(ν_t) ≤ (C / γ) ∫ g_t |u_t|² dμ`
   (`eq:heavy-ball-controlled`).
5. For all `0 ≤ s ≤ t ≤ T`,
   `H_β(ν_t) ≤ exp (-β (t - s) / 2) H_β(ν_s) + (C / γ) ∫_s^t exp (-β (t - r) / 2) ∫ g_r |u_r|² dμ dr`
   (`eq:heavy-ball-integrated`). -/
theorem controlled_modified_entropy_estimate :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {d : ℕ} (T : ℝ) (_hT : 0 ≤ T)
      (U : EuclideanSpace ℝ (Fin d) → ℝ) (_hU : ContDiff ℝ ∞ U)
      (hZ : Integrable (fun x => Real.exp (-U x)) volume)
      (K : ℝ) (_hK : 0 < K)
      (_hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v)
      (γ : ℝ) (_hγ : 0 < γ)
      (ν : C(Icc 0 T, ProbabilityMeasure
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
      (g : Icc 0 T → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ)
      (hg0 : ∀ s, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d))), 0 ≤ g s z)
      (hmass : ∀ s, (∫ z, g s z ∂(gibbsMeasure volume U hZ).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d)))) = 1)
      (_hν : ∀ s, (ν s : Measure _) =
        ((gibbsMeasure volume U hZ).prod
          (stdGaussian (EuclideanSpace ℝ (Fin d)))).withDensity
          (fun z => ENNReal.ofReal (g s z)))
      (_hinitialEntropy : klDiv (ν ⟨0, ⟨le_rfl, _hT⟩⟩ : Measure _)
        ((gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) < ⊤)
      (_hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T _hT t))
        (hg0 (projIcc 0 T _hT t)) (hmass (projIcc 0 T _hT t))
        ∂volume.restrict (Ioo 0 T)) < ⊤)
      (u : (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) →
        EuclideanSpace ℝ (Fin d))
      (_hu_meas : Measurable u)
      (_hu_ctrl : (∫⁻ t, ∫⁻ z, ENNReal.ofReal (g (projIcc 0 T _hT t) z * ‖u (t, z)‖ ^ 2)
        ∂(gibbsMeasure volume U hZ).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
        ∂volume.restrict (Ioo 0 T)) < ⊤),
    let V := EuclideanSpace ℝ (Fin d)
    let P := V × V
    let Z := ℝ × P
    let μ_X : Measure V := gibbsMeasure volume U hZ
    let μ_X_pm : ProbabilityMeasure V := ⟨μ_X, isProbabilityMeasure_gibbsMeasure hZ⟩
    let μ : Measure P := μ_X.prod (stdGaussian V)
    let κ := probabilityCurveKernel _hT ν
    let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : Z → ℝ := fun p => w p.2 * f p
    let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    let β : ℝ := c₀ * min γ (K / γ)
    let ctrlEnergy : ℝ → ℝ := fun t => ∫ z : P, f (t, z) * ‖u (t, z)‖ ^ 2 ∂μ
    (∀ φ : 𝓓(Ω, ℝ),
      (∫ p in Ω, ρ p *
        (fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1 + u p)) +
          γ * (velocityLaplacian φ p - fderiv ℝ φ p (0, (0, p.2.2))))) = 0) →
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
      let D : Icc 0 T → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 ((ν t).map Prod.fst) μ_X_pm).toReal
      let C_cur : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t z.1⟫ ∂(ν t : Measure P)
      let H_tot : Icc 0 T → ℝ := fun t => (klDiv (ν t : Measure P) μ).toReal
      let H_β : Icc 0 T → ℝ := fun t => H_tot t + β * C_cur t + β * γ * D t
      let H_β_ext : ℝ → ℝ := fun t => H_β (projIcc 0 T _hT t)
      (∀ t : Icc 0 T, klDiv (ν t : Measure P) μ < ⊤) ∧
      Continuous H_β ∧
      BoundedVariationOn H_β_ext (Icc 0 T) ∧
      (∀ t : Icc 0 T, (1 / 2 : ℝ) * H_tot t ≤ H_β t ∧ H_β t ≤ 2 * H_tot t) ∧
      IntegrableOn ctrlEnergy (Ioo 0 T) volume ∧
      (∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
        (∀ t, 0 ≤ η t) →
        -(∫ t in Ioo 0 T, H_β_ext t * deriv η t) + (β / 2 : ℝ) * (∫ t in Ioo 0 T, H_β_ext t * η t) ≤
          (C / γ) * (∫ t in Ioo 0 T, ctrlEnergy t * η t)) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
        H_β_ext t ≤ Real.exp (-(β / 2 : ℝ) * (t - s)) * H_β_ext s +
          (C / γ) * ∫ r in s..t, Real.exp (-(β / 2 : ℝ) * (t - r)) * ctrlEnergy r) := by
  refine ⟨(1 / 4 : ℝ), by norm_num, (2 : ℝ), by norm_num, ?_⟩
  intro d T hT U hU hZ K hK hHessian γ hγ ν g hg0 hmass hν hinitialEntropy hFisher
    u hu_meas hu_ctrl V P Z μ_X μ_X_pm μ κ f w ρ Ω β ctrlEnergy hpde
  have hμ_X2_real : (∫⁻ x : V, ENNReal.ofReal (‖x‖ ^ 2) ∂(μ_X_pm : Measure V)) < ⊤ :=
    lintegral_norm_sq_gibbsMeasure_lt_top_of_strong_convex hU hK hHessian hZ
  have hμ_X2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_X_pm : Measure V)) < ⊤ := by
    have heq : (fun x : V => ‖x‖ₑ ^ (2 : ℝ)) = fun x : V => ENNReal.ofReal (‖x‖ ^ 2) := by
      funext x; rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    change (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂μ_X) < ⊤
    rwa [heq]
  have hμ2 : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂μ) < ⊤ :=
    lintegral_phase_norm_sq_lt_top_of_strong_convex hU hK hHessian hZ
  have hT2 := talagrand_of_strong_convex hU hK hHessian hZ
  dsimp only at hT2
  have hinitial2 : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂(ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P)) < ⊤ :=
    lintegral_phase_norm_sq_lt_top_of_talagrand_klDiv (μ_X := μ_X_pm) hμ_X2_real hK hT2 hinitialEntropy
  obtain ⟨H, hH_sm, _hH_mem, hH_wg, hH_en, hW_ctrl_meas, hW_ctrl_act, hW_ctrl_loc, _h_ident, h_equiv⟩ :=
    weak_langevin_pde_iff_controlled_current hT U hU hZ γ ν g hg0 hmass hν hFisher u hu_meas hu_ctrl
  let W_ctrl : Z → V := fun p => f p • u p - (γ * (2 * Real.sqrt (f p))) • H p
  have hweak_zero : ∀ φ : 𝓓(Ω, ℝ), (∫ p in Ω, fderiv ℝ φ p
      ((ρ p, (ρ p • p.2.2, -ρ p • gradient U p.2.1 + w p.2 • W_ctrl p)))) = 0 :=
    h_equiv.mp hpde
  have hcomp := finite_action_comparison T hT U hU hZ K hHessian hμ2 ν g hg0 hmass hν
    hinitial2 hinitialEntropy W_ctrl hW_ctrl_meas hW_ctrl_act hFisher ⟨hW_ctrl_loc, hweak_zero⟩
  have hσ_ent : klDiv (μ_X_pm : Measure V) μ_X ≠ ⊤ := by
    change klDiv μ_X μ_X ≠ ⊤; simp [klDiv_self]
  have hcomp_σ := hcomp.2.2 μ_X_pm hμ_X2 hσ_ent
  refine ⟨hcomp_σ.1, fun T_opt hT_meas hT_push hT_opt => ?_⟩
  have hmain := hcomp_σ.2 T_opt hT_meas hT_push hT_opt
  obtain ⟨hD_cont, hC_cont, _hD_dwithin, _hD_deriv, hD_ftc, hC_bv, hkl_all, hInt_all, hCtrl_ae, hdist_cmp⟩ := hmain
  obtain ⟨G_chain, _hG_sm, hG_wg, hchain_fib, _hchain_abs, hchain_ii, _hchain_lt, hchain_AC, hchain_eq⟩ :=
    hcomp.2.1
  let D : Icc 0 T → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 ((ν t).map Prod.fst) μ_X_pm).toReal
  let C_cur : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t z.1⟫ ∂(ν t : Measure P)
  let H_tot : Icc 0 T → ℝ := fun t => (klDiv (ν t : Measure P) μ).toReal
  let H_β : Icc 0 T → ℝ := fun t => H_tot t + β * C_cur t + β * γ * D t
  let H_β_ext : ℝ → ℝ := fun t => H_β (projIcc 0 T hT t)
  have hkl_all_lt : ∀ t : Icc 0 T, klDiv (ν t : Measure P) μ < ⊤ := fun t => (hkl_all t).1.lt_top
  have hH_tot_cont : Continuous H_tot := by
    have hc : ContinuousOn (fun t : ℝ => H_tot (projIcc 0 T hT t)) (Icc 0 T) := by
      dsimp only [H_tot, μ, μ_X, gibbsMeasure]
      simpa only [uIcc_of_le hT] using hchain_AC.continuousOn
    have hcomp_c : ContinuousOn (fun x : Icc 0 T => H_tot (projIcc 0 T hT x.1)) Set.univ :=
      hc.comp continuous_subtype_val.continuousOn (fun x _ => x.2)
    have heq : (fun x : Icc 0 T => H_tot (projIcc 0 T hT x.1)) = H_tot := by
      funext x; simp [projIcc_of_mem hT x.2]
    rw [heq] at hcomp_c
    exact continuousOn_univ.mp hcomp_c
  have hH_β_cont : Continuous H_β :=
    (hH_tot_cont.add (continuous_const.mul hC_cont)).add (continuous_const.mul hD_cont)
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hβ_le_γ : β ≤ (1 / 4 : ℝ) * γ := by
    dsimp only [β]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have hβ_le_Kγ : β ≤ (1 / 4 : ℝ) * (K / γ) := by
    dsimp only [β]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  have hβγ_le_K : β * γ ≤ (1 / 4 : ℝ) * K := by
    calc
      β * γ ≤ ((1 / 4 : ℝ) * (K / γ)) * γ := mul_le_mul_of_nonneg_right hβ_le_Kγ hγ.le
      _ = (1 / 4 : ℝ) * K := by field_simp [hγ.ne']
  have hβ_le_sqrtK : β ≤ (1 / 4 : ℝ) * Real.sqrt K := by
    have hsq : (min γ (K / γ)) ^ 2 ≤ K := by
      rcases le_total γ (K / γ) with hle | hle
      · rw [min_eq_left hle, sq]
        calc
          γ * γ ≤ γ * (K / γ) := mul_le_mul_of_nonneg_left hle hγ.le
          _ = K := by field_simp [hγ.ne']
      · rw [min_eq_right hle, sq]
        calc
          (K / γ) * (K / γ) ≤ γ * (K / γ) := mul_le_mul_of_nonneg_right hle (by positivity)
          _ = K := by field_simp [hγ.ne']
    have hmin_le : min γ (K / γ) ≤ Real.sqrt K := by
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at h1
    dsimp only [β]
    exact mul_le_mul_of_nonneg_left hmin_le (by norm_num)
  have h_equiv_pt : ∀ t : Icc 0 T, (1 / 2 : ℝ) * H_tot t ≤ H_β t ∧ H_β t ≤ 2 * H_tot t := by
    intro t
    have hkl_x_lt : klDiv ((ν t : Measure P).fst) μ_X < ⊤ := by
      have hfst : ((ν t).map Prod.fst : Measure V) = (ν t : Measure P).fst := rfl
      rw [← hfst]; exact (hkl_all t).2.lt_top
    have hD_le_Hx : K * D t ≤ (klDiv ((ν t : Measure P).fst) μ_X).toReal := by
      have h2 := hT2 ((ν t).map Prod.fst)
      have hfst : ((ν t).map Prod.fst : Measure V) = (ν t : Measure P).fst := rfl
      rw [hfst] at h2
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hkl_all t).2) h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
      dsimp only [D]
      have halg : K * ((1 / 2 : ℝ) * (transportCost 2 ((ν t).map Prod.fst) μ_X_pm).toReal) ≤
          K * ((1 / 2 : ℝ) * ((2 / K) * (klDiv ((ν t : Measure P).fst) μ_X).toReal)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr (by norm_num)) hK.le
      have hsimp : K * ((1 / 2 : ℝ) * ((2 / K) * (klDiv ((ν t : Measure P).fst) μ_X).toReal)) =
          (klDiv ((ν t : Measure P).fst) μ_X).toReal := by field_simp [hK.ne']
      linarith
    have hHx_le_Htot : (klDiv ((ν t : Measure P).fst) μ_X).toReal ≤ H_tot t := by
      have hsplit := toReal_klDiv_prod_eq_fst_add (μ := μ_X) (κ := stdGaussian V) (hkl_all t).1
      have hnn : 0 ≤ (klDiv (ν t : Measure P) (((ν t : Measure P).fst).prod (stdGaussian V))).toReal :=
        ENNReal.toReal_nonneg
      dsimp only [H_tot]
      linarith
    have hD_nn : 0 ≤ D t := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
    have hHtot_nn : 0 ≤ H_tot t := ENNReal.toReal_nonneg
    have hD_bd : β * γ * D t ≤ (1 / 4 : ℝ) * H_tot t := by
      have h1 : β * γ * D t ≤ ((1 / 4 : ℝ) * K) * D t := mul_le_mul_of_nonneg_right hβγ_le_K hD_nn
      linarith [h1, hD_le_Hx, hHx_le_Htot]
    have hC_bd : |C_cur t| ≤ (Real.sqrt K)⁻¹ * H_tot t :=
      abs_current_le_inv_sqrt_mul_entropy_of_talagrand hZ hK hT2 (hkl_all t).1.lt_top
        (hT_meas t) (hT_push t) (hT_opt t)
    have hβC_bd : |β * C_cur t| ≤ (1 / 4 : ℝ) * H_tot t := by
      rw [abs_mul, abs_of_nonneg hβ_pos.le]
      calc
        β * |C_cur t| ≤ ((1 / 4 : ℝ) * Real.sqrt K) * ((Real.sqrt K)⁻¹ * H_tot t) :=
          mul_le_mul hβ_le_sqrtK hC_bd (abs_nonneg _) (by positivity)
        _ = (1 / 4 : ℝ) * H_tot t := by
          have hs_ne : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
          field_simp [hs_ne]
    have hβC_abs := abs_le.mp hβC_bd
    dsimp only [H_β]
    constructor <;> linarith [mul_nonneg (mul_nonneg hβ_pos.le hγ.le) hD_nn, hβC_abs.1, hβC_abs.2]
  have hH_tot_ext_bv : BoundedVariationOn (fun t => H_tot (projIcc 0 T hT t)) (Icc 0 T) := by
    let Φ : ℝ → ℝ := fun u => ∫ z, inner ℝ (W_ctrl (u, z)) (G_chain (u, z)) / g (projIcc 0 T hT u) z ∂μ
    have hΦ_int : IntegrableOn Φ (Ioo 0 T) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).1 hchain_ii
    have h_rew : ∀ t ∈ Icc 0 T, H_tot (projIcc 0 T hT t) =
        H_tot ⟨0, ⟨le_rfl, hT⟩⟩ + ∫ r in (0 : ℝ)..t, Φ r := fun t ht => by
      have hc := hchain_eq 0 ⟨le_rfl, hT⟩ t ht ht.1
      change (klDiv (ν (projIcc 0 T hT t) : Measure P) μ).toReal -
          (klDiv (ν (projIcc 0 T hT 0) : Measure P) μ).toReal = ∫ r in (0 : ℝ)..t, Φ r at hc
      rw [projIcc_of_mem hT ⟨le_rfl, hT⟩] at hc
      dsimp only [H_tot]; linarith
    have h_bv := boundedVariationOn_intervalIntegral_loc hT hΦ_int
    exact boundedVariationOn_congr_loc (boundedVariationOn_add_loc (boundedVariationOn_const_loc _ _) h_bv)
      h_rew
  have hD_ext_bv : BoundedVariationOn (fun t => D (projIcc 0 T hT t)) (Icc 0 T) := by
    have hC_int : IntegrableOn (fun r => C_cur (projIcc 0 T hT r)) (Ioo 0 T) volume := by
      have hc : Continuous (fun r : ℝ => C_cur (projIcc 0 T hT r)) :=
        hC_cont.comp continuous_projIcc
      exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h_rew : ∀ t ∈ Icc 0 T, D (projIcc 0 T hT t) =
        D ⟨0, ⟨le_rfl, hT⟩⟩ + ∫ r in (0 : ℝ)..t, C_cur (projIcc 0 T hT r) := fun t ht => by
      have hf := hD_ftc ⟨0, ⟨le_rfl, hT⟩⟩ ⟨t, ht⟩
      dsimp only [ContinuousMap.coe_mk] at hf
      have hproj : projIcc 0 T hT t = ⟨t, ht⟩ := projIcc_of_mem hT ht
      dsimp only [D] at hf ⊢
      rw [hproj]; linarith
    have h_bv := boundedVariationOn_intervalIntegral_loc hT hC_int
    exact boundedVariationOn_congr_loc (boundedVariationOn_add_loc (boundedVariationOn_const_loc _ _) h_bv)
      h_rew
  have hH_β_bv : BoundedVariationOn H_β_ext (Icc 0 T) := by
    have hc_bv := boundedVariationOn_smul_loc (c := β) hC_bv
    have hd_bv := boundedVariationOn_smul_loc (c := β * γ) hD_ext_bv
    have h1 := boundedVariationOn_add_loc (boundedVariationOn_add_loc hH_tot_ext_bv hc_bv) hd_bv
    exact boundedVariationOn_congr_loc h1 fun t _ => rfl
  obtain ⟨hctrlEnergy_int, hchain_diss⟩ :=
    heavyBall_chain_dissipation_ae hT U hU hZ γ hγ ν g hg0 hmass hν hFisher u hu_meas hu_ctrl
      H hH_sm hH_wg hH_en G_chain hG_wg hchain_fib
  have hctrl_diss :=
    heavyBall_ctrl_dissipation_ae hT U hZ K hK γ ν g hg0 hmass hν u hu_meas hu_ctrl
      H hH_sm hH_wg hH_en hFisher T_opt hT_meas hT_opt hT2 hkl_all
  have h_dist : ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      (∀ t, 0 ≤ η t) →
      -(∫ t in Ioo 0 T, H_β_ext t * deriv η t) + (β / 2 : ℝ) * (∫ t in Ioo 0 T, H_β_ext t * η t) ≤
        (2 / γ) * (∫ t in Ioo 0 T, ctrlEnergy t * η t) := by
    intro η hη_cd hη_supp hη_sub hη_nn
    rcases hT.eq_or_lt with rfl | hT_pos
    · simp
    let Φ : ℝ → ℝ := fun t => ∫ z, inner ℝ (W_ctrl (t, z)) (G_chain (t, z)) / g (projIcc 0 T hT t) z ∂μ
    have hΦ_int : IntegrableOn Φ (Ioo 0 T) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT_pos.le).1 hchain_ii
    have hH_tot_ftc : ∀ t ∈ Icc 0 T,
        H_tot (projIcc 0 T hT t) - H_tot (projIcc 0 T hT 0) = ∫ r in (0 : ℝ)..t, Φ r := fun t ht => by
      have hc := hchain_eq 0 ⟨le_rfl, hT_pos.le⟩ t ht ht.1
      change (klDiv (ν (projIcc 0 T hT t) : Measure P) μ).toReal -
          (klDiv (ν (projIcc 0 T hT 0) : Measure P) μ).toReal = ∫ r in (0 : ℝ)..t, Φ r at hc
      exact hc
    have h_ibp_Htot := integral_Ioo_mul_deriv_of_intervalIntegral hT_pos hΦ_int hH_tot_ftc
      hη_cd hη_supp hη_sub
    have hC_int : IntegrableOn (fun r => C_cur (projIcc 0 T hT r)) (Ioo 0 T) volume :=
      (hC_cont.comp continuous_projIcc).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hD_ftc_ext : ∀ t ∈ Icc 0 T,
        D (projIcc 0 T hT t) - D (projIcc 0 T hT 0) =
          ∫ r in (0 : ℝ)..t, C_cur (projIcc 0 T hT r) := fun t ht => by
      have hf := hD_ftc ⟨0, ⟨le_rfl, hT_pos.le⟩⟩ ⟨t, ht⟩
      rw [projIcc_of_mem hT_pos.le ⟨le_rfl, hT_pos.le⟩, projIcc_of_mem hT_pos.le ht]
      exact hf
    have h_ibp_D := integral_Ioo_mul_deriv_of_intervalIntegral hT_pos hC_int hD_ftc_ext
      hη_cd hη_supp hη_sub
    have h_cmp_C := (hdist_cmp η hη_cd hη_supp hη_sub hη_nn).2
    have hHtot_ext_cont : ContinuousOn (fun t => H_tot (projIcc 0 T hT_pos.le t)) (Icc 0 T) :=
      (hH_tot_cont.comp continuous_projIcc).continuousOn
    have hC_ext_cont : ContinuousOn (fun t => C_cur (projIcc 0 T hT_pos.le t)) (Icc 0 T) :=
      (hC_cont.comp continuous_projIcc).continuousOn
    have hD_ext_cont : ContinuousOn (fun t => D (projIcc 0 T hT_pos.le t)) (Icc 0 T) :=
      (hD_cont.comp continuous_projIcc).continuousOn
    have hd_cont : Continuous (deriv η) := hη_cd.continuous_deriv (by norm_num)
    have hi_d_Htot : IntegrableOn (fun t => H_tot (projIcc 0 T hT_pos.le t) * deriv η t) (Ioo 0 T) volume :=
      (hHtot_ext_cont.mul hd_cont.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi_d_C : IntegrableOn (fun t => C_cur (projIcc 0 T hT_pos.le t) * deriv η t) (Ioo 0 T) volume :=
      (hC_ext_cont.mul hd_cont.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi_d_D : IntegrableOn (fun t => D (projIcc 0 T hT_pos.le t) * deriv η t) (Ioo 0 T) volume :=
      (hD_ext_cont.mul hd_cont.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h_split_deriv : -(∫ t in Ioo 0 T, H_β_ext t * deriv η t) =
        -(∫ t in Ioo 0 T, H_tot (projIcc 0 T hT_pos.le t) * deriv η t) +
          β * (-(∫ t in Ioo 0 T, C_cur (projIcc 0 T hT_pos.le t) * deriv η t)) +
          (β * γ) * (-(∫ t in Ioo 0 T, D (projIcc 0 T hT_pos.le t) * deriv η t)) := by
      have h_int_split : (∫ t in Ioo 0 T, H_β_ext t * deriv η t) =
          (∫ t in Ioo 0 T, H_tot (projIcc 0 T hT_pos.le t) * deriv η t) +
            β * (∫ t in Ioo 0 T, C_cur (projIcc 0 T hT_pos.le t) * deriv η t) +
            (β * γ) * (∫ t in Ioo 0 T, D (projIcc 0 T hT_pos.le t) * deriv η t) := by
        have hi12_d : IntegrableOn (fun t =>
            H_tot (projIcc 0 T hT_pos.le t) * deriv η t + β * (C_cur (projIcc 0 T hT_pos.le t) * deriv η t))
            (Ioo 0 T) volume := hi_d_Htot.add (hi_d_C.const_mul β)
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add hi_d_Htot (hi_d_C.const_mul β),
          ← integral_add hi12_d (hi_d_D.const_mul (β * γ))]
        exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by dsimp only [H_β_ext, H_β]; ring
      rw [h_int_split]
      ring
    have hσ0 : (klDiv (μ_X_pm : Measure V)
        (volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U x) / ∫ y, Real.exp (-U y)))).toReal = 0 := by
      change (klDiv μ_X μ_X).toReal = 0; simp [klDiv_self]
    rw [hσ0] at h_cmp_C
    simp_rw [sub_zero] at h_cmp_C
    let H_v_ext : ℝ → ℝ := fun t =>
      H_tot (projIcc 0 T hT_pos.le t) - (klDiv ((ν (projIcc 0 T hT_pos.le t)).map Prod.fst : Measure V) μ_X).toReal
    let Ctrl_ext : ℝ → ℝ := fun t => ∫ z : P, ⟪W_ctrl (t, z), z.1 - T_opt (projIcc 0 T hT_pos.le t) z.1⟫ ∂μ
    have hHv_eq : ∀ t, H_v_ext t = (klDiv (ν (projIcc 0 T hT_pos.le t) : Measure P)
        ((ν (projIcc 0 T hT_pos.le t) : Measure P).fst.prod (stdGaussian V))).toReal := fun t => by
      have hsplit := toReal_klDiv_prod_eq_fst_add (μ := μ_X) (κ := stdGaussian V)
        (hkl_all (projIcc 0 T hT_pos.le t)).1
      have hfst : ((ν (projIcc 0 T hT_pos.le t)).map Prod.fst : Measure V) =
          (ν (projIcc 0 T hT_pos.le t) : Measure P).fst := rfl
      dsimp only [H_v_ext, H_tot]
      rw [hfst, hsplit]
      ring
    have hη_bound := hη_supp.exists_bound_of_continuous hη_cd.continuous
    obtain ⟨M_η, hM_η⟩ := hη_bound
    have hi_Φ_η : IntegrableOn (fun t => Φ t * η t) (Ioo 0 T) volume := by
      refine (hΦ_int.norm.const_mul (max M_η 0)).mono' ?_ ?_
      · exact hΦ_int.aestronglyMeasurable.mul hη_cd.continuous.aestronglyMeasurable
      · filter_upwards with t
        rw [norm_mul, mul_comm (max M_η 0) _]
        exact mul_le_mul_of_nonneg_left ((hM_η t).trans (le_max_left _ _)) (norm_nonneg _)
    have hi_ctrl_η : IntegrableOn (fun t => ctrlEnergy t * η t) (Ioo 0 T) volume := by
      refine (hctrlEnergy_int.norm.const_mul (max M_η 0)).mono' ?_ ?_
      · exact hctrlEnergy_int.aestronglyMeasurable.mul hη_cd.continuous.aestronglyMeasurable
      · filter_upwards with t
        rw [norm_mul, mul_comm (max M_η 0) _]
        exact mul_le_mul_of_nonneg_left ((hM_η t).trans (le_max_left _ _)) (norm_nonneg _)
    have hi_Hβ_η : IntegrableOn (fun t => H_β_ext t * η t) (Ioo 0 T) volume :=
      ((hH_β_cont.comp continuous_projIcc).continuousOn.mul hη_cd.continuous.continuousOn).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hi_Htot_η : IntegrableOn (fun t => H_tot (projIcc 0 T hT_pos.le t) * η t) (Ioo 0 T) volume :=
      (hHtot_ext_cont.mul hη_cd.continuous.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi_Hv_η : IntegrableOn (fun t => H_v_ext t * η t) (Ioo 0 T) volume :=
      (hInt_all.2.2.1.norm.const_mul (max M_η 0)).mono'
        (hInt_all.2.2.1.aestronglyMeasurable.mul hη_cd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun t => by
          rw [norm_mul, mul_comm (max M_η 0) _]
          exact mul_le_mul_of_nonneg_left ((hM_η t).trans (le_max_left _ _)) (norm_nonneg _))
    have hi_C_η : IntegrableOn (fun t => C_cur (projIcc 0 T hT_pos.le t) * η t) (Ioo 0 T) volume :=
      (hC_ext_cont.mul hη_cd.continuous.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi_D_η : IntegrableOn (fun t => D (projIcc 0 T hT_pos.le t) * η t) (Ioo 0 T) volume :=
      (hD_ext_cont.mul hη_cd.continuous.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi_Ctrl_η : IntegrableOn (fun t => Ctrl_ext t * η t) (Ioo 0 T) volume :=
      (hInt_all.2.2.2.norm.const_mul (max M_η 0)).mono'
        (hInt_all.2.2.2.aestronglyMeasurable.mul hη_cd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun t => by
          rw [norm_mul, mul_comm (max M_η 0) _]
          exact mul_le_mul_of_nonneg_left ((hM_η t).trans (le_max_left _ _)) (norm_nonneg _))
    have h_pt_sum : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (Φ t + β * (3 * H_v_ext t + Ctrl_ext t - H_tot (projIcc 0 T hT_pos.le t) -
            K * D (projIcc 0 T hT_pos.le t)) + β * γ * C_cur (projIcc 0 T hT_pos.le t)) * η t ≤
          ((2 / γ) * ctrlEnergy t - (β / 2 : ℝ) * H_β_ext t) * η t := by
      filter_upwards [hchain_diss, hctrl_diss] with t ht_ch ht_ct
      rw [← hHv_eq t] at ht_ch
      have hHtot_bd : -H_tot (projIcc 0 T hT_pos.le t) ≤ -(1 / 2 : ℝ) * H_β_ext t := by
        have h2 := (h_equiv_pt (projIcc 0 T hT_pos.le t)).2
        dsimp only [H_β_ext]; linarith
      have hHv_nn : 0 ≤ H_v_ext t := by
        rw [hHv_eq t]; exact ENNReal.toReal_nonneg
      have hD_nn : 0 ≤ D (projIcc 0 T hT_pos.le t) := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
      have hHv_cancel : -(3 * γ / 2 : ℝ) * H_v_ext t + 3 * β * H_v_ext t ≤ 0 := by
        have h1 : 3 * β ≤ 3 * ((1 / 4 : ℝ) * γ) := mul_le_mul_of_nonneg_left hβ_le_γ (by norm_num)
        nlinarith
      have hD_cancel : -β * K * D (projIcc 0 T hT_pos.le t) + β * (K / 2) * D (projIcc 0 T hT_pos.le t) ≤ 0 := by
        have hβK : 0 ≤ β * K := mul_nonneg hβ_pos.le hK.le
        nlinarith
      have hu_coef : (1 / γ) * ctrlEnergy t + (β * (1 / K)) * ctrlEnergy t ≤ (2 / γ) * ctrlEnergy t := by
        have hce_nn : 0 ≤ ctrlEnergy t := integral_nonneg fun z => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
        have hβ_div_K : β * (1 / K) ≤ 1 / γ := by
          calc
            β * (1 / K) ≤ ((1 / 4 : ℝ) * (K / γ)) * (1 / K) :=
              mul_le_mul_of_nonneg_right hβ_le_Kγ (by positivity)
            _ = 1 / (4 * γ) := by field_simp [hK.ne', hγ.ne']
            _ ≤ 1 / γ := by
              rw [one_div_le_one_div (by positivity) hγ]
              linarith
        calc
          (1 / γ) * ctrlEnergy t + (β * (1 / K)) * ctrlEnergy t
              = (1 / γ + β * (1 / K)) * ctrlEnergy t := by ring
          _ ≤ (1 / γ + 1 / γ) * ctrlEnergy t :=
              mul_le_mul_of_nonneg_right (by linarith [hβ_div_K]) hce_nn
          _ = (2 / γ) * ctrlEnergy t := by ring
      have h_inner : Φ t + β * (3 * H_v_ext t + Ctrl_ext t - H_tot (projIcc 0 T hT_pos.le t) -
            K * D (projIcc 0 T hT_pos.le t)) + β * γ * C_cur (projIcc 0 T hT_pos.le t) ≤
          (2 / γ) * ctrlEnergy t - (β / 2 : ℝ) * H_β_ext t := by
        have ht_ch' : Φ t ≤ -(3 * γ / 2 : ℝ) * H_v_ext t + (1 / γ) * ctrlEnergy t := ht_ch
        have hct' : Ctrl_ext t ≤ (K / 2 : ℝ) * D (projIcc 0 T hT_pos.le t) +
            (1 / K) * ctrlEnergy t - γ * C_cur (projIcc 0 T hT_pos.le t) := ht_ct
        have hβ_ct : β * Ctrl_ext t ≤ β * (K / 2) * D (projIcc 0 T hT_pos.le t) +
            (β * (1 / K)) * ctrlEnergy t - β * γ * C_cur (projIcc 0 T hT_pos.le t) := by
          have h1 := mul_le_mul_of_nonneg_left hct' hβ_pos.le
          have hdist : β * ((K / 2 : ℝ) * D (projIcc 0 T hT_pos.le t) +
                (1 / K) * ctrlEnergy t - γ * C_cur (projIcc 0 T hT_pos.le t)) =
              β * (K / 2) * D (projIcc 0 T hT_pos.le t) +
                (β * (1 / K)) * ctrlEnergy t - β * γ * C_cur (projIcc 0 T hT_pos.le t) := by ring
          rwa [hdist] at h1
        have hβ_Htot : β * (-H_tot (projIcc 0 T hT_pos.le t)) ≤ -(β / 2 : ℝ) * H_β_ext t := by
          have h1 := mul_le_mul_of_nonneg_left hHtot_bd hβ_pos.le
          have hdist : β * (-(1 / 2 : ℝ) * H_β_ext t) = -(β / 2 : ℝ) * H_β_ext t := by ring
          rwa [hdist] at h1
        have hrew_l : Φ t + β * (3 * H_v_ext t + Ctrl_ext t - H_tot (projIcc 0 T hT_pos.le t) -
              K * D (projIcc 0 T hT_pos.le t)) + β * γ * C_cur (projIcc 0 T hT_pos.le t) =
            Φ t + 3 * β * H_v_ext t + β * Ctrl_ext t + β * (-H_tot (projIcc 0 T hT_pos.le t)) -
              β * K * D (projIcc 0 T hT_pos.le t) + β * γ * C_cur (projIcc 0 T hT_pos.le t) := by ring
        rw [hrew_l]
        linarith [ht_ch', hβ_ct, hβ_Htot, hHv_cancel, hD_cancel, hu_coef]
      exact mul_le_mul_of_nonneg_right h_inner (hη_nn t)
    have h_lhs_int : IntegrableOn (fun t =>
        (Φ t + β * (3 * H_v_ext t + Ctrl_ext t - H_tot (projIcc 0 T hT_pos.le t) -
            K * D (projIcc 0 T hT_pos.le t)) + β * γ * C_cur (projIcc 0 T hT_pos.le t)) * η t)
        (Ioo 0 T) volume := by
      have hrew : (fun t => (Φ t + β * (3 * H_v_ext t + Ctrl_ext t - H_tot (projIcc 0 T hT_pos.le t) -
            K * D (projIcc 0 T hT_pos.le t)) + β * γ * C_cur (projIcc 0 T hT_pos.le t)) * η t) =
          fun t => (Φ t * η t + β * ((3 * (H_v_ext t * η t) + Ctrl_ext t * η t) -
            H_tot (projIcc 0 T hT_pos.le t) * η t - K * (D (projIcc 0 T hT_pos.le t) * η t))) +
            (β * γ) * (C_cur (projIcc 0 T hT_pos.le t) * η t) := funext fun t => by ring
      rw [hrew]
      exact (hi_Φ_η.add ((((hi_Hv_η.const_mul 3).add hi_Ctrl_η).sub hi_Htot_η).sub
        (hi_D_η.const_mul K) |>.const_mul β)).add (hi_C_η.const_mul (β * γ))
    have h_rhs_int : IntegrableOn (fun t => ((2 / γ) * ctrlEnergy t - (β / 2 : ℝ) * H_β_ext t) * η t)
        (Ioo 0 T) volume := by
      have hrew : (fun t => ((2 / γ) * ctrlEnergy t - (β / 2 : ℝ) * H_β_ext t) * η t) =
          fun t => (2 / γ) * (ctrlEnergy t * η t) - (β / 2 : ℝ) * (H_β_ext t * η t) :=
        funext fun t => by ring
      rw [hrew]
      exact (hi_ctrl_η.const_mul (2 / γ)).sub (hi_Hβ_η.const_mul (β / 2))
    have h_int_mono := integral_mono_ae h_lhs_int h_rhs_int h_pt_sum
    have h_lhs_eval : (∫ t in Ioo 0 T,
        (Φ t + β * (3 * H_v_ext t + Ctrl_ext t - H_tot (projIcc 0 T hT_pos.le t) -
            K * D (projIcc 0 T hT_pos.le t)) + β * γ * C_cur (projIcc 0 T hT_pos.le t)) * η t) =
        (∫ t in Ioo 0 T, Φ t * η t) +
          β * (∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t) -
          β * (∫ t in Ioo 0 T, (H_tot (projIcc 0 T hT_pos.le t) + K * D (projIcc 0 T hT_pos.le t)) * η t) +
          (β * γ) * (∫ t in Ioo 0 T, C_cur (projIcc 0 T hT_pos.le t) * η t) := by
      have hrew : (fun t => (Φ t + β * (3 * H_v_ext t + Ctrl_ext t - H_tot (projIcc 0 T hT_pos.le t) -
            K * D (projIcc 0 T hT_pos.le t)) + β * γ * C_cur (projIcc 0 T hT_pos.le t)) * η t) =
          fun t => (Φ t * η t + (β * ((3 * H_v_ext t + Ctrl_ext t) * η t) -
            β * ((H_tot (projIcc 0 T hT_pos.le t) + K * D (projIcc 0 T hT_pos.le t)) * η t))) +
            (β * γ) * (C_cur (projIcc 0 T hT_pos.le t) * η t) := funext fun t => by ring
      have ha1 : IntegrableOn (fun t => (3 * H_v_ext t + Ctrl_ext t) * η t) (Ioo 0 T) volume := by
        have hr : (fun t => (3 * H_v_ext t + Ctrl_ext t) * η t) =
            fun t => 3 * (H_v_ext t * η t) + Ctrl_ext t * η t := funext fun t => by ring
        rw [hr]; exact (hi_Hv_η.const_mul 3).add hi_Ctrl_η
      have ha2 : IntegrableOn (fun t => (H_tot (projIcc 0 T hT_pos.le t) +
            K * D (projIcc 0 T hT_pos.le t)) * η t) (Ioo 0 T) volume := by
        have hr : (fun t => (H_tot (projIcc 0 T hT_pos.le t) + K * D (projIcc 0 T hT_pos.le t)) * η t) =
            fun t => H_tot (projIcc 0 T hT_pos.le t) * η t + K * (D (projIcc 0 T hT_pos.le t) * η t) :=
          funext fun t => by ring
        rw [hr]; exact hi_Htot_η.add (hi_D_η.const_mul K)
      have ha12_sub : IntegrableOn (fun t => β * ((3 * H_v_ext t + Ctrl_ext t) * η t) -
            β * ((H_tot (projIcc 0 T hT_pos.le t) + K * D (projIcc 0 T hT_pos.le t)) * η t)) (Ioo 0 T) volume :=
        (ha1.const_mul β).sub (ha2.const_mul β)
      have ha12_all : IntegrableOn (fun t => Φ t * η t +
            (β * ((3 * H_v_ext t + Ctrl_ext t) * η t) -
              β * ((H_tot (projIcc 0 T hT_pos.le t) + K * D (projIcc 0 T hT_pos.le t)) * η t))) (Ioo 0 T) volume :=
        hi_Φ_η.add ha12_sub
      rw [hrew, integral_add ha12_all (hi_C_η.const_mul (β * γ)),
        integral_add hi_Φ_η ha12_sub,
        integral_sub (ha1.const_mul β) (ha2.const_mul β),
        integral_const_mul, integral_const_mul, integral_const_mul]
      ring
    have h_rhs_eval : (∫ t in Ioo 0 T, ((2 / γ) * ctrlEnergy t - (β / 2 : ℝ) * H_β_ext t) * η t) =
        (2 / γ) * (∫ t in Ioo 0 T, ctrlEnergy t * η t) - (β / 2 : ℝ) * (∫ t in Ioo 0 T, H_β_ext t * η t) := by
      have hrew : (fun t => ((2 / γ) * ctrlEnergy t - (β / 2 : ℝ) * H_β_ext t) * η t) =
          fun t => (2 / γ) * (ctrlEnergy t * η t) - (β / 2 : ℝ) * (H_β_ext t * η t) :=
        funext fun t => by ring
      rw [hrew, integral_sub (hi_ctrl_η.const_mul (2 / γ)) (hi_Hβ_η.const_mul (β / 2)),
        integral_const_mul, integral_const_mul]
    rw [h_lhs_eval, h_rhs_eval] at h_int_mono
    have h_cmp_β : β *
        (-(∫ t in Ioo 0 T, C_cur (projIcc 0 T hT_pos.le t) * deriv η t) +
          ∫ t in Ioo 0 T, (H_tot (projIcc 0 T hT_pos.le t) + K * D (projIcc 0 T hT_pos.le t)) * η t) ≤
        β * ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t :=
      mul_le_mul_of_nonneg_left h_cmp_C hβ_pos.le
    rw [h_split_deriv, h_ibp_Htot, h_ibp_D]
    linarith [h_cmp_β, h_int_mono]
  refine ⟨hkl_all_lt, hH_β_cont, hH_β_bv, h_equiv_pt, hctrlEnergy_int, h_dist, ?_⟩
  have hdec := exp_decay_of_distributional_deriv_add_le hT (β / 2)
    (hH_β_cont.comp continuous_projIcc).continuousOn
    (hctrlEnergy_int.const_mul (2 / γ)) fun η hη_cd hη_supp hη_sub hη_nn => by
      have hrew : (∫ t in Ioo 0 T, ((2 / γ) * ctrlEnergy t) * η t) =
          (2 / γ) * ∫ t in Ioo 0 T, ctrlEnergy t * η t := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by ring
      rw [hrew]
      exact h_dist η hη_cd hη_supp hη_sub hη_nn
  intro s hs t ht hst
  have hst_dec := hdec s hs t ht hst
  have hint_eq : (∫ τ in s..t, Real.exp (-(β / 2) * (t - τ)) * ((2 / γ) * ctrlEnergy τ)) =
      (2 / γ) * ∫ r in s..t, Real.exp (-(β / 2) * (t - r)) * ctrlEnergy r := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ => by ring
  rw [hint_eq] at hst_dec
  exact hst_dec

end ModifiedEntropyProposition

end SpaceTimeHWI.Kinetic

end

