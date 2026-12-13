/-
Li--Lu, arXiv:2611.04831v2, Theorem 1.2 (`thm:kinetic-evi`):
Kinetic evolution variational inequality along the underdamped Langevin semigroup.
-/
module

public import SpaceTimeHWI.Kinetic.LangevinEntropyBalance
public import SpaceTimeHWI.Kinetic.WeakComparison
public import SpaceTimeHWI.Probability.ConditionalGaussianHWI
public import SpaceTimeHWI.Transport.MapUniqueness
import SpaceTimeHWI.Kinetic.CurveDensity
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kinetic evolution variational inequality (Theorem 1.2, `thm:kinetic-evi`)

Specialization of Theorem 4.1 (`finite_action_comparison`) to an underdamped
Langevin evolution `g_t = P_t^* g` via Proposition 4.8
(`langevinDensitySemigroupL1_controlled_current_and_entropy_balance`):

1. `kinetic_evi_on_interval`: finite-horizon `[0, T]` kinetic EVI relative to any
   comparator `σ ∈ P₂(ℝᵈ)` with `Ent(σ | μ_X) < ∞`.
2. `kinetic_evi`: master Theorem 1.2 (`thm:kinetic-evi`) on `[0, ∞)` and in `𝒟'(0, ∞)`:
   `D_σ(g_t)` is continuously differentiable on `[0, ∞)` with derivative `C_σ(g_t)`,
   `C_σ(g_t)` is continuous on `[0, ∞)` and locally of bounded variation, and in `𝒟'(0, ∞)`,
   `d²/dt² D_σ(g_t) + γ d/dt D_σ(g_t) + Ent_μ(g_t) - Ent(σ | μ_X) + K D_σ(g_t) ≤ 3 Ent_v(g_t) ≤ (3/2) I_v(g_t)`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Transport
open SpaceTimeHWI.Paper
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology Distributions

namespace SpaceTimeHWI.Kinetic

set_option autoImplicit false

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

section Helpers

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Phase" => WithLp 2 (V × V)

theorem isProbabilityMeasure_langevin_slice
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) (t : ℝ)
    (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hf0 : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)] (f : P → ℝ))
    (hf1 : (∫ z, (f : P → ℝ) z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1) :
    IsProbabilityMeasure (((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
      (fun z => ENNReal.ofReal ((langevinDensitySemigroupL1 U hU hZ hK γ hγ t f : P → ℝ) z))) := by
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
  let g := langevinDensitySemigroupL1 U hU hZ hK γ hγ t f
  have hg0 : 0 ≤ᵐ[μ] (g : P → ℝ) := langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ t hf0
  have hg1 : (∫ z, (g : P → ℝ) z ∂μ) = 1 :=
    (integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ t f).trans hf1
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := integral_eq_lintegral_of_nonneg_ae hg0 (Lp.aestronglyMeasurable g)
  rw [hg1] at hint
  have hlt : (∫⁻ z, ENNReal.ofReal ((g : P → ℝ) z) ∂μ) < ⊤ := by
    have hle : (∫⁻ z, ENNReal.ofReal ((g : P → ℝ) z) ∂μ) ≤ ∫⁻ z, ‖(g : P → ℝ) z‖ₑ ∂μ := by
      refine lintegral_mono fun z => ?_
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)] at hle
    exact lt_of_le_of_lt hle (Lp.memLp g).eLpNorm_lt_top
  rw [← ENNReal.ofReal_toReal hlt.ne, ← hint, ENNReal.ofReal_one]

private lemma transportCost_lt_top_of_second_moments {μ σ : ProbabilityMeasure V}
    (hμ2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ : Measure V)) < ⊤)
    (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤) :
    transportCost 2 μ σ < ⊤ := by
  have hprod := transportCost_le_of_isCoupling (p := 2) (isCoupling_prod μ σ)
  refine hprod.trans_lt ?_
  have hle : (∫⁻ z : V × V, edist z.1 z.2 ^ (2 : ℝ) ∂((μ : Measure V).prod σ)) ≤
      (∫⁻ z : V × V, ((2 : ℝ≥0∞) ^ (2 : ℝ)) * (‖z.1‖ₑ ^ (2 : ℝ) + ‖z.2‖ₑ ^ (2 : ℝ))
        ∂((μ : Measure V).prod σ)) := by
    refine lintegral_mono fun z => ?_
    have hed : edist z.1 z.2 ≤ ‖z.1‖ₑ + ‖z.2‖ₑ := by
      rw [eDist_eq_eNorm_sub]
      exact eNorm_sub_le
    have hpow : (‖z.1‖ₑ + ‖z.2‖ₑ) ^ (2 : ℝ) ≤
        (2 : ℝ≥0∞) ^ (2 : ℝ) * (‖z.1‖ₑ ^ (2 : ℝ) + ‖z.2‖ₑ ^ (2 : ℝ)) := by
      calc
        (‖z.1‖ₑ + ‖z.2‖ₑ) ^ (2 : ℝ) ≤ ((2 : ℝ≥0∞) * max ‖z.1‖ₑ ‖z.2‖ₑ) ^ (2 : ℝ) := by
          gcongr
          calc ‖z.1‖ₑ + ‖z.2‖ₑ ≤ max ‖z.1‖ₑ ‖z.2‖ₑ + max ‖z.1‖ₑ ‖z.2‖ₑ :=
              add_le_add (le_max_left _ _) (le_max_right _ _)
            _ = 2 * max ‖z.1‖ₑ ‖z.2‖ₑ := (two_mul _).symm
        _ = (2 : ℝ≥0∞) ^ (2 : ℝ) * (max ‖z.1‖ₑ ‖z.2‖ₑ) ^ (2 : ℝ) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ ≤ (2 : ℝ≥0∞) ^ (2 : ℝ) * (‖z.1‖ₑ ^ (2 : ℝ) + ‖z.2‖ₑ ^ (2 : ℝ)) := by
            gcongr
            rcases le_total ‖z.1‖ₑ ‖z.2‖ₑ with h | h
            · simp [max_eq_right h]
            · simp [max_eq_left h]
    exact (ENNReal.rpow_le_rpow hed (by positivity)).trans hpow
  refine hle.trans_lt ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
  have h1 : (∫⁻ z : V × V, ‖z.1‖ₑ ^ (2 : ℝ) ∂((μ : Measure V).prod σ)) =
      ∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ : Measure V) := by
    rw [lintegral_prod _ (by fun_prop)]
    simp [lintegral_const, measure_univ]
  have h2 : (∫⁻ z : V × V, ‖z.2‖ₑ ^ (2 : ℝ) ∂((μ : Measure V).prod σ)) =
      ∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V) := by
    rw [lintegral_prod _ (by fun_prop)]
    simp [lintegral_const, measure_univ]
  rw [h1, h2]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp))
    (ENNReal.add_lt_top.mpr ⟨hμ2, hσ2⟩)

private lemma integral_Ioo_mul_deriv_of_intervalIntegral_evi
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

private lemma setIntegral_Ioi_eq_setIntegral_Ioo {T : ℝ} (F φ : ℝ → ℝ)
    (hsupp : tsupport φ ⊆ Ioo 0 T) :
    (∫ t in Ioi 0, F t * φ t) = ∫ t in Ioo 0 T, F t * φ t := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => by simp [image_eq_zero_of_notMem_tsupport (fun hm => ht (hsupp hm).1)]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => by simp [image_eq_zero_of_notMem_tsupport (fun hm => ht (hsupp hm))])]

private lemma boundedVariationOn_congr_evi {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : BoundedVariationOn f s) (heq : ∀ t ∈ s, g t = f t) :
    BoundedVariationOn g s := by
  have h : eVariationOn g s = eVariationOn f s := by
    unfold eVariationOn
    refine iSup_congr fun p => Finset.sum_congr rfl fun i _ => ?_
    rw [heq _ (p.2.2.2 (i + 1)), heq _ (p.2.2.2 i)]
  simpa [BoundedVariationOn, h] using hf

end Helpers

section KineticEVI

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Phase" => WithLp 2 (V × V)
local notation "Z" => ℝ × P

/-- **Finite-horizon kinetic EVI (`[0, T]`)**: specialization of `finite_action_comparison`
to a Langevin semigroup curve `ν_t = (P_t^* f) μ`, identifying the control term with `-γ C_σ(g_t)`
and bounding conditional velocity entropy by `(1/2) I_v(g_t)`. -/
theorem kinetic_evi_on_interval
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (hμ2 : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) < ⊤)
    {γ : ℝ} (hγ : 0 < γ) {T : ℝ} (hT : 0 < T)
    (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hf0 : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)] (f : P → ℝ))
    (hf1 : (∫ z, (f : P → ℝ) z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1)
    (hinitial2 : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂(((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
        (fun z => ENNReal.ofReal ((f : P → ℝ) z)))) < ⊤)
    (hinitialEntropy : klDiv (((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
        (fun z => ENNReal.ofReal ((f : P → ℝ) z)))
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)) < ⊤)
    (σ : ProbabilityMeasure V)
    (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    (hσ_ent : klDiv (σ : Measure V) (gibbsMeasure volume U hZ) ≠ ⊤) :
    let μ_X : Measure V := gibbsMeasure volume U hZ
    let μ : Measure P := μ_X.prod (stdGaussian V)
    let ν := langevinProbabilityCurve U hU hZ hK γ hγ.le hT.le f hf0 hf1
    let μ_spatial : C(Icc 0 T, ProbabilityMeasure V) :=
      ⟨fun t => (ν t).map Prod.fst, (ProbabilityMeasure.continuous_map continuous_fst).comp ν.continuous⟩
    let g : Icc (0 : ℝ) T → P → ℝ := fun s z =>
      (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le s.1 f : P → ℝ) z
    (∃ T_opt : Icc 0 T → V → V,
      ∀ t : Icc 0 T, Measurable (T_opt t) ∧
        ((μ_spatial t : Measure V).map (T_opt t) = (σ : Measure V)) ∧
        (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) =
          transportCost 2 (μ_spatial t) σ) ∧
    ∀ (T_opt : Icc 0 T → V → V)
      (_hT_meas : ∀ t : Icc 0 T, Measurable (T_opt t))
      (_hT_push : ∀ t : Icc 0 T, (μ_spatial t : Measure V).map (T_opt t) = (σ : Measure V))
      (_hT_opt : ∀ t : Icc 0 T,
        (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂(μ_spatial t : Measure V)) =
          transportCost 2 (μ_spatial t) σ),
      let D : Icc 0 T → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 (μ_spatial t) σ).toReal
      let D_ext : ℝ → ℝ := fun t => D (projIcc 0 T hT.le t)
      let C : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t z.1⟫ ∂(ν t : Measure P)
      let C_ext : ℝ → ℝ := fun t => C (projIcc 0 T hT.le t)
      let H_tot : Icc 0 T → ℝ := fun t => (klDiv (ν t : Measure P) μ).toReal
      let H_x : Icc 0 T → ℝ := fun t => (klDiv (μ_spatial t : Measure V) μ_X).toReal
      let H_v : Icc 0 T → ℝ := fun t => H_tot t - H_x t
      let H_σ : ℝ := (klDiv (σ : Measure V) μ_X).toReal
      let H_tot_ext : ℝ → ℝ := fun t => H_tot (projIcc 0 T hT.le t)
      let H_x_ext : ℝ → ℝ := fun t => H_x (projIcc 0 T hT.le t)
      let H_v_ext : ℝ → ℝ := fun t => H_v (projIcc 0 T hT.le t)
      let I_v : ℝ → ℝ := fun t =>
        (velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT.le t).1 hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT.le t).1 f).trans hf1)).toReal
      Continuous D ∧
      Continuous C ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt D_ext (C_ext t) (Icc 0 T) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt D_ext (C_ext t) t) ∧
      (∀ s t : Icc 0 T, D t - D s = ∫ r in s.1..t.1, C_ext r) ∧
      BoundedVariationOn C_ext (Icc 0 T) ∧
      (∀ t : Icc 0 T, klDiv (ν t : Measure P) μ ≠ ⊤ ∧ klDiv (μ_spatial t : Measure V) μ_X ≠ ⊤) ∧
      (IntegrableOn H_tot_ext (Ioo 0 T) volume ∧ IntegrableOn H_x_ext (Ioo 0 T) volume ∧
        IntegrableOn H_v_ext (Ioo 0 T) volume ∧ IntegrableOn I_v (Ioo 0 T) volume) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), 2 * H_v_ext t ≤ I_v t) ∧
      (∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
        (∀ t, 0 ≤ η t) →
        ((∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t) -
            γ * (∫ t in Ioo 0 T, D_ext t * deriv η t) +
            (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
          ∫ t in Ioo 0 T, (3 * H_v_ext t) * η t) ∧
        (-(∫ t in Ioo 0 T, C_ext t * deriv η t) +
            γ * (∫ t in Ioo 0 T, C_ext t * η t) +
            (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
          ∫ t in Ioo 0 T, (3 * H_v_ext t) * η t) ∧
        (∫ t in Ioo 0 T, (3 * H_v_ext t) * η t) ≤
          ∫ t in Ioo 0 T, ((3 / 2 : ℝ) * I_v t) * η t) := by
  intro μ_X μ ν μ_spatial g
  let τ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hg0 : ∀ s : Icc (0 : ℝ) T, ∀ᵐ z ∂μ, 0 ≤ g s z := fun s =>
    langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le s.1 hf0
  have hmass : ∀ s : Icc (0 : ℝ) T, (∫ z, g s z ∂μ) = 1 := fun s => by
    dsimp only [g]
    rw [integral_langevinDensitySemigroupL1, hf1]
  have hν : ∀ s : Icc (0 : ℝ) T,
      (ν s : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (g s z)) := fun s =>
    langevinProbabilityCurve_apply_coe U hU hZ hK γ hγ.le hT.le f hf0 hf1 s
  have hν0_eq : (ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P) =
      μ.withDensity (fun z => ENNReal.ofReal ((f : P → ℝ) z)) := by
    rw [hν ⟨0, ⟨le_rfl, hT.le⟩⟩]
    congr 1; funext z; dsimp only [g]
    rw [langevinDensitySemigroupL1_zero U hU hZ hK γ hγ.le, one_apply_eq_self]
  have hinitial2_ν : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂(ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)) < ⊤ := by
    simpa only [hν0_eq] using hinitial2
  have hinitialEntropy_ν : klDiv (ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P) μ < ⊤ := by
    simpa only [hν0_eq] using hinitialEntropy
  have hbal := langevinDensitySemigroupL1_controlled_current_and_entropy_balance
    U hU hZ hK hμ2 hγ hT.le f hf0 hf1 hinitial2 hinitialEntropy
  obtain ⟨hν_mom2, _, hFisher_raw, ⟨H, hH_sm, hH_mem, hH_wg, hW_meas, _, hW_act_lt, hW_loc, hW_weak⟩,
    _, _, hFisher_ii, _, _⟩ := hbal
  let κ := probabilityCurveKernel hT.le ν
  let f_joint : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
  let W : Z → V := fun p => -((γ * (2 * Real.sqrt (f_joint p))) • H p)
  have hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
      (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t)) ∂τ) < ⊤ := by
    have hcongr : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
        (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t)) ∂τ) =
        ∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT.le t).1 hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT.le t).1 f).trans hf1)
          ∂τ :=
      lintegral_congr fun t =>
        velocityFisherInformation_congr_ae U hZ _ _ _ hU _ _ Filter.EventuallyEq.rfl
    rw [hcongr]
    exact hFisher_raw
  have hcomp := finite_action_comparison T hT.le U hU hZ K hK hμ2 ν g hg0 hmass hν
    hinitial2_ν hinitialEntropy_ν W hW_meas hW_act_lt hFisher ⟨hW_loc, hW_weak⟩
  have hcomp_σ := hcomp.2.2 σ hσ2 hσ_ent
  refine ⟨hcomp_σ.1, fun T_opt hT_meas hT_push hT_opt => ?_⟩
  obtain ⟨hD_cont, hC_cont, hD_dwithin, hD_deriv, hD_ftc, hC_bv, hkl_all, hInt_all, _, hdist_cmp⟩ :=
    hcomp_σ.2 T_opt hT_meas hT_push hT_opt
  let D : Icc 0 T → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 (μ_spatial t) σ).toReal
  let D_ext : ℝ → ℝ := fun t => D (projIcc 0 T hT.le t)
  let C : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t z.1⟫ ∂(ν t : Measure P)
  let C_ext : ℝ → ℝ := fun t => C (projIcc 0 T hT.le t)
  let H_tot : Icc 0 T → ℝ := fun t => (klDiv (ν t : Measure P) μ).toReal
  let H_x : Icc 0 T → ℝ := fun t => (klDiv (μ_spatial t : Measure V) μ_X).toReal
  let H_v : Icc 0 T → ℝ := fun t => H_tot t - H_x t
  let H_σ : ℝ := (klDiv (σ : Measure V) μ_X).toReal
  let H_tot_ext : ℝ → ℝ := fun t => H_tot (projIcc 0 T hT.le t)
  let H_x_ext : ℝ → ℝ := fun t => H_x (projIcc 0 T hT.le t)
  let H_v_ext : ℝ → ℝ := fun t => H_v (projIcc 0 T hT.le t)
  let Ctrl_ext : ℝ → ℝ := fun t => ∫ z : P, ⟪W (t, z), z.1 - T_opt (projIcc 0 T hT.le t) z.1⟫ ∂μ
  let I_v : ℝ → ℝ := fun t =>
    (velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
      (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT.le t).1 hf0)
      ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT.le t).1 f).trans hf1)).toReal
  have hI_v_int : IntegrableOn I_v (Ioo 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).1 hFisher_ii
  have hrn := narrow_curve_joint_density hT.le ν μ g hg0 hmass hν
  change Measurable f_joint ∧ (∀ p, 0 ≤ f_joint p) ∧
    (∀ t, Integrable (fun z => f_joint (t, z)) μ ∧ (∫ z, f_joint (t, z) ∂μ) = 1 ∧
      μ.withDensity (fun z => ENNReal.ofReal (f_joint (t, z))) = κ t) ∧
    ∀ s : Icc 0 T, (fun z => f_joint (s.1, z)) =ᵐ[μ] g s at hrn
  have hagree (t : ℝ) : (fun z => f_joint (t, z)) =ᵐ[μ] g (projIcc 0 T hT.le t) :=
    kernel_density_ae_eq_of_withDensity κ μ t
      (integrable_of_integral_eq_one (hmass (projIcc 0 T hT.le t))).aemeasurable
      (hg0 (projIcc 0 T hT.le t)) (hν (projIcc 0 T hT.le t))
  have hH_sq_int : Integrable (fun p : Z => ‖H p‖ ^ 2) (τ.prod μ) :=
    (memLp_two_iff_integrable_sq hH_mem.norm.aestronglyMeasurable).mp hH_mem.norm
  have hH_en_lt : (∫⁻ t, (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ ∂τ) < ⊤ := by
    have hm0 : Measurable fun p : Z => ENNReal.ofReal (‖H p‖ ^ 2) :=
      (hH_sm.measurable.norm.pow_const 2).ennreal_ofReal
    have hm_t : (∫⁻ t, (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ ∂τ) =
        (4 : ℝ≥0∞) * ∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2) ∂τ.prod μ := by
      calc
        (∫⁻ t, (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ ∂τ)
            = ∫⁻ t, ∫⁻ z, (4 : ℝ≥0∞) * ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ ∂τ :=
              lintegral_congr fun t => (lintegral_const_mul' (4 : ℝ≥0∞) _ (by simp)).symm
        _ = ∫⁻ p, (4 : ℝ≥0∞) * ENNReal.ofReal (‖H p‖ ^ 2) ∂τ.prod μ :=
              (lintegral_prod _ (measurable_const.mul hm0).aemeasurable).symm
        _ = (4 : ℝ≥0∞) * ∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2) ∂τ.prod μ :=
              lintegral_const_mul' (4 : ℝ≥0∞) _ (by simp)
    have h_prod_lt : (∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2) ∂τ.prod μ) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hH_sq_int (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_lt_top
    rw [hm_t]
    exact ENNReal.mul_lt_top (by simp) h_prod_lt
  have hH_aem : AEMeasurable
      (fun t : ℝ => (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ) τ :=
    (measurable_const.mul
      ((hH_sm.measurable.norm.pow_const 2).ennreal_ofReal.lintegral_prod_right')).aemeasurable
  have hH_lt_ae := ae_lt_top' hH_aem hH_en_lt.ne
  have h_ident_ae : ∀ᵐ t ∂τ, Ctrl_ext t = -γ * C_ext t ∧ 2 * H_v_ext t ≤ I_v t := by
    filter_upwards [hH_wg, hH_lt_ae] with t ht_wg ht_lt
    let s : Icc 0 T := projIcc 0 T hT.le t
    have hf_t_meas : Measurable (fun z => f_joint (t, z)) := hrn.1.comp measurable_prodMk_left
    have hf_t_nn : ∀ z, 0 ≤ f_joint (t, z) := fun z => hrn.2.1 (t, z)
    have hf_t_mass : (∫ z, f_joint (t, z) ∂μ) = 1 := (hrn.2.2.1 t).2.1
    have hν_eq : μ.withDensity (fun z => ENNReal.ofReal (f_joint (t, z))) = (ν s : Measure P) :=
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
      (memLp_two_iff_integrable_sq_norm
        (hH_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable).mpr hH_t_sq_int
    let q_t : V → ℝ := fun x => ∫ v, f_joint (t, (x, v)) ∂stdGaussian V
    let ξ_t : V → V := fun x => x - T_opt s x
    have hξ_meas : Measurable ξ_t := measurable_id.sub (hT_meas s)
    have hmarg := density_marginal_properties hf_t_meas hf_t_nn hf_t_mass
    have hqm : Measurable q_t := hf_t_meas.stronglyMeasurable.integral_prod_right'.measurable
    have hq_fst : ((ν s : Measure P).fst) = μ_X.withDensity (fun x => ENNReal.ofReal (q_t x)) := by
      have h1 := hmarg.2.2.2
      rw [hν_eq] at h1
      exact h1
    have hq_nn : ∀ x, 0 ≤ q_t x := fun x => integral_nonneg fun v => hf_t_nn (x, v)
    have h_sp_mom2 : (∫⁻ x : V, ‖x‖ₑ ^ (2 : ℝ) ∂(μ_spatial s : Measure V)) < ⊤ := by
      have hm_toLp : Continuous (WithLp.toLp 2 : P → Phase) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous
      have hrew : (((ν s).map (WithLp.toLp 2)).map (fun z : Phase => z.fst) : Measure V) =
          (μ_spatial s : Measure V) := by
        dsimp only [μ_spatial, ContinuousMap.coe_mk]
        rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
          ProbabilityMeasure.toMeasure_map,
          Measure.map_map (WithLp.continuous_fst 2 V V).measurable hm_toLp.measurable]
        rfl
      rw [← hrew, ProbabilityMeasure.toMeasure_map,
        lintegral_map (by fun_prop) (WithLp.continuous_fst 2 V V).measurable]
      refine lt_of_le_of_lt (lintegral_mono fun z => ?_) (hν_mom2 s)
      rw [eNorm_two_withLp_prod z]
      exact le_self_add
    have hdisp_fst_lint : (∫⁻ x : V, ENNReal.ofReal (‖ξ_t x‖ ^ 2) ∂((ν s : Measure P).fst)) =
        transportCost 2 (μ_spatial s) σ := by
      have hfst : ((μ_spatial s : ProbabilityMeasure V) : Measure V) = (ν s : Measure P).fst := rfl
      rw [← hfst, ← hT_opt s]
      refine lintegral_congr fun x => ?_
      rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    have hdisp_fst_lt : (∫⁻ x : V, ENNReal.ofReal (‖ξ_t x‖ ^ 2) ∂((ν s : Measure P).fst)) < ⊤ := by
      rw [hdisp_fst_lint]
      exact transportCost_lt_top_of_second_moments h_sp_mom2 hσ2
    have hdisp_fst_int : Integrable (fun x => ‖ξ_t x‖ ^ 2) ((ν s : Measure P).fst) :=
      (lintegral_ofReal_ne_top_iff_integrable (hξ_meas.norm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun _ => sq_nonneg _)).mp hdisp_fst_lt.ne
    have hξ_int : Integrable (fun x => q_t x * ‖ξ_t x‖ ^ 2) μ_X := by
      have hi := hdisp_fst_int
      rw [hq_fst, integrable_withDensity_iff_integrable_smul₀' hqm.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
      refine hi.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hq_nn x)]
    obtain ⟨_, _, hscore_eq⟩ :=
      integral_velocity_score_inner_spatial_eq hZ hf_t_meas hf_t_nn hf_t_mass
        ht_wg hH_t_mem hξ_meas.aemeasurable hξ_int
    have hC_eq : C_ext t = ∫ z : P, f_joint (t, z) * ⟪z.2, ξ_t z.1⟫ ∂μ := by
      dsimp only [C_ext, C, s, ξ_t]
      rw [← hν_eq, integral_withDensity_eq_integral_toReal_smul hf_t_meas.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_t_nn z)]
    have hCtrl_eq : Ctrl_ext t = -γ * C_ext t := by
      change ∫ z : P, ⟪W (t, z), ξ_t z.1⟫ ∂μ = -γ * C_ext t
      have hpt' : (fun z : P => ⟪W (t, z), ξ_t z.1⟫) =
          fun z : P => (-γ) * ⟪(2 * Real.sqrt (f_joint (t, z))) • H (t, z), ξ_t z.1⟫ := by
        funext z
        dsimp only [W]
        rw [inner_neg_left, real_inner_smul_left, real_inner_smul_left]
        ring
      rw [hpt', integral_const_mul, hscore_eq, ← hC_eq]
    have hlsi := conditional_gaussian_lsi hZ hf_t_meas hf_t_nn hf_t_mass ht_wg hH_t_mem
    have hsplit_kl := toReal_klDiv_prod_eq_fst_add (μ := μ_X) (κ := stdGaussian V) (hkl_all s).1
    have hHv_le : H_v_ext t ≤ 2 * ∫ z : P, ‖H (t, z)‖ ^ 2 ∂μ := by
      have hfst_eq : ((ν s : Measure P).fst) = (μ_spatial s : Measure V) := rfl
      dsimp only [H_v_ext, H_v, H_tot, H_x, s]
      rw [← hfst_eq]
      have h2 := hlsi.2
      rw [hν_eq] at h2
      linarith
    have hfisher_t_eq : I_v t = 4 * ∫ z : P, ‖H (t, z)‖ ^ 2 ∂μ := by
      have hcongr := velocityFisherInformation_congr_ae U hZ (g s)
        (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le s.1 hf0)
        ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le s.1 f).trans hf1) hU
        (Eventually.of_forall hf_t_nn) hf_t_mass (hagree t).symm
      dsimp only [I_v, s]
      rw [hcongr, velocityFisherInformation_eq_lintegral U hZ _
        (Eventually.of_forall hf_t_nn) hf_t_mass ht_wg,
        ENNReal.toReal_mul, show (4 : ℝ≥0∞).toReal = 4 by norm_num]
      congr 1
      exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
        ((hH_sm.measurable.comp measurable_prodMk_left).norm.pow_const 2).aestronglyMeasurable).symm
    refine ⟨hCtrl_eq, by linarith⟩
  have hHv_le_Iv_ae : ∀ᵐ t ∂τ, 2 * H_v_ext t ≤ I_v t := h_ident_ae.mono fun _ ht => ht.2
  have hC_int_Ioo : IntegrableOn C_ext (Ioo 0 T) volume :=
    (hC_cont.comp continuous_projIcc).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hD_ftc_ext : ∀ t ∈ Icc 0 T, D_ext t - D_ext 0 = ∫ r in (0 : ℝ)..t, C_ext r := fun t ht => by
    have h1 := hD_ftc ⟨0, ⟨le_rfl, hT.le⟩⟩ ⟨t, ht⟩
    have hp0 : projIcc 0 T hT.le 0 = ⟨0, ⟨le_rfl, hT.le⟩⟩ :=
      projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩
    have hpt : projIcc 0 T hT.le t = ⟨t, ht⟩ := projIcc_of_mem hT.le ht
    dsimp only [D_ext]
    rw [hp0, hpt]
    exact h1
  refine ⟨hD_cont, hC_cont, hD_dwithin, hD_deriv, hD_ftc, hC_bv, hkl_all,
    ⟨hInt_all.1, hInt_all.2.1, hInt_all.2.2.1, hI_v_int⟩, hHv_le_Iv_ae, ?_⟩
  intro η hη_cd hη_supp hη_sub hη_nn
  obtain ⟨hcmp2, hcmp1⟩ := hdist_cmp η hη_cd hη_supp hη_sub hη_nn
  change (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t) +
      (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
    ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t at hcmp2
  change -(∫ t in Ioo 0 T, C_ext t * deriv η t) +
      (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
    ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t at hcmp1
  obtain ⟨M_η, hM_η⟩ := hη_supp.exists_bound_of_continuous hη_cd.continuous
  have hHv_η_int : IntegrableOn (fun t => (3 * H_v_ext t) * η t) (Ioo 0 T) volume := by
    refine ((hInt_all.2.2.1.const_mul 3).norm.const_mul M_η).mono'
      ((hInt_all.2.2.1.aestronglyMeasurable.const_mul 3).mul hη_cd.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, mul_comm M_η _]
    exact mul_le_mul_of_nonneg_left (hM_η t) (norm_nonneg _)
  have hCtrl_η_int : IntegrableOn (fun t => Ctrl_ext t * η t) (Ioo 0 T) volume := by
    refine (hInt_all.2.2.2.norm.const_mul M_η).mono'
      (hInt_all.2.2.2.aestronglyMeasurable.mul hη_cd.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, mul_comm M_η _]
    exact mul_le_mul_of_nonneg_left (hM_η t) (norm_nonneg _)
  have hIv_η_int : IntegrableOn (fun t => ((3 / 2 : ℝ) * I_v t) * η t) (Ioo 0 T) volume := by
    refine ((hI_v_int.const_mul (3 / 2 : ℝ)).norm.const_mul M_η).mono'
      ((hI_v_int.aestronglyMeasurable.const_mul (3 / 2 : ℝ)).mul hη_cd.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, mul_comm M_η _]
    exact mul_le_mul_of_nonneg_left (hM_η t) (norm_nonneg _)
  have h_rhs_split : (∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t) =
      (∫ t in Ioo 0 T, (3 * H_v_ext t) * η t) - γ * ∫ t in Ioo 0 T, C_ext t * η t := by
    have hpt : (fun t => (3 * H_v_ext t + Ctrl_ext t) * η t) =
        fun t => (3 * H_v_ext t) * η t + Ctrl_ext t * η t := by
      funext t; ring
    have hctrl_eq : (∫ t in Ioo 0 T, Ctrl_ext t * η t) = -γ * ∫ t in Ioo 0 T, C_ext t * η t := by
      have hae : (fun t => Ctrl_ext t * η t) =ᵐ[τ] fun t => (-γ) * (C_ext t * η t) := by
        filter_upwards [h_ident_ae] with t ht
        rw [ht.1]
        ring
      rw [integral_congr_ae hae, integral_const_mul]
    rw [hpt, integral_add hHv_η_int hCtrl_η_int, hctrl_eq]
    ring
  have hibp := integral_Ioo_mul_deriv_of_intervalIntegral_evi hT hC_int_Ioo hD_ftc_ext
    hη_cd hη_supp hη_sub
  have h_iv_le : (∫ t in Ioo 0 T, (3 * H_v_ext t) * η t) ≤
      ∫ t in Ioo 0 T, ((3 / 2 : ℝ) * I_v t) * η t := by
    refine integral_mono_ae hHv_η_int hIv_η_int ?_
    filter_upwards [hHv_le_Iv_ae] with t ht
    have h3 : 3 * H_v_ext t ≤ (3 / 2 : ℝ) * I_v t := by linarith
    exact mul_le_mul_of_nonneg_right h3 (hη_nn t)
  refine ⟨?_, ?_, h_iv_le⟩
  · change (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t) -
        γ * (∫ t in Ioo 0 T, D_ext t * deriv η t) +
        (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
      ∫ t in Ioo 0 T, (3 * H_v_ext t) * η t
    rw [h_rhs_split, ← hibp] at hcmp2
    linarith [hcmp2]
  · change -(∫ t in Ioo 0 T, C_ext t * deriv η t) +
        γ * (∫ t in Ioo 0 T, C_ext t * η t) +
        (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
      ∫ t in Ioo 0 T, (3 * H_v_ext t) * η t
    linarith [hcmp1, h_rhs_split]

/-- **Theorem 1.2 (`thm:kinetic-evi`) of Li--Lu (`arXiv:2611.04831v2`)**:
for any smooth semiconvex potential `U` with `∇²U ⪰ K I` and `μ ∈ P₂(ℝ^{2d})`, any friction
`γ > 0`, any finite-moment finite-entropy initial density `g` relative to `μ` with Langevin path
`g_t = P_t^* g`, and any spatial comparator `σ ∈ P₂(ℝᵈ)` with `Ent(σ | μ_X) < ∞`:
1. `D_σ(g_t) = (1/2) W₂²(q_t μ_X, σ)` is `C¹` on `[0, ∞)` with derivative `C_σ(g_t)`,
2. `C_σ(g_t)` is continuous on `[0, ∞)` and locally of bounded variation,
3. in `𝒟'(0, ∞)`, `d²/dt² D_σ(g_t) + γ d/dt D_σ(g_t) + Ent_μ(g_t) - Ent(σ | μ_X) + K D_σ(g_t) ≤ 3 Ent_v(g_t) ≤ (3/2) I_v(g_t)`. -/
theorem kinetic_evi
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (hμ2 : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) < ⊤)
    {γ : ℝ} (hγ : 0 < γ)
    (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hf0 : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)] (f : P → ℝ))
    (hf1 : (∫ z, (f : P → ℝ) z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1)
    (hinitial2 : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂(((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
        (fun z => ENNReal.ofReal ((f : P → ℝ) z)))) < ⊤)
    (hinitialEntropy : klDiv (((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
        (fun z => ENNReal.ofReal ((f : P → ℝ) z)))
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)) < ⊤)
    (σ : ProbabilityMeasure V)
    (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    (hσ_ent : klDiv (σ : Measure V) (gibbsMeasure volume U hZ) ≠ ⊤) :
    let μ_X : Measure V := gibbsMeasure volume U hZ
    let μ : Measure P := μ_X.prod (stdGaussian V)
    let ν_t : ℝ → ProbabilityMeasure P := fun t =>
      ⟨μ.withDensity (fun z => ENNReal.ofReal
          ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : P → ℝ) z)),
        isProbabilityMeasure_langevin_slice U hU hZ hK γ hγ.le t f hf0 hf1⟩
    let μ_x : ℝ → ProbabilityMeasure V := fun t => (ν_t t).map Prod.fst
    let D_σ : ℝ → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 (μ_x t) σ).toReal
    let H_tot : ℝ → ℝ := fun t => (klDiv (ν_t t : Measure P) μ).toReal
    let H_x : ℝ → ℝ := fun t => (klDiv (μ_x t : Measure V) μ_X).toReal
    let H_v : ℝ → ℝ := fun t => H_tot t - H_x t
    let H_σ : ℝ := (klDiv (σ : Measure V) μ_X).toReal
    let I_v : ℝ → ℝ := fun t =>
      (velocityFisherInformation U hZ (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : P → ℝ)
        (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le t hf0)
        ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f).trans hf1)).toReal
    (∃ T_opt : ℝ → V → V,
      ∀ t ∈ Ici (0 : ℝ), Measurable (T_opt t) ∧
        (μ_x t : Measure V).map (T_opt t) = (σ : Measure V) ∧
        (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂(μ_x t : Measure V)) =
          transportCost 2 (μ_x t) σ) ∧
    ∀ (T_opt : ℝ → V → V)
      (_hT_meas : ∀ t ∈ Ici (0 : ℝ), Measurable (T_opt t))
      (_hT_push : ∀ t ∈ Ici (0 : ℝ), (μ_x t : Measure V).map (T_opt t) = (σ : Measure V))
      (_hT_opt : ∀ t ∈ Ici (0 : ℝ),
        (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂(μ_x t : Measure V)) =
          transportCost 2 (μ_x t) σ),
      let C_σ : ℝ → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t z.1⟫ ∂(ν_t t : Measure P)
      ContinuousOn D_σ (Ici 0) ∧
      ContinuousOn C_σ (Ici 0) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt D_σ (C_σ t) (Ici 0) t) ∧
      (∀ t ∈ Ioi (0 : ℝ), HasDerivAt D_σ (C_σ t) t) ∧
      (∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), D_σ t - D_σ s = ∫ r in s..t, C_σ r) ∧
      (∀ T : ℝ, 0 ≤ T → BoundedVariationOn C_σ (Icc 0 T)) ∧
      (∀ t ∈ Ici (0 : ℝ), klDiv (ν_t t : Measure P) μ < ⊤ ∧ klDiv (μ_x t : Measure V) μ_X < ⊤) ∧
      (∀ T : ℝ, 0 ≤ T → IntegrableOn H_tot (Ioo 0 T) volume ∧
        IntegrableOn H_x (Ioo 0 T) volume ∧ IntegrableOn H_v (Ioo 0 T) volume ∧
        IntegrableOn I_v (Ioo 0 T) volume) ∧
      (∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioi 0 →
        (∀ t, 0 ≤ η t) →
        ((∫ t in Ioi 0, D_σ t * deriv (deriv η) t) -
            γ * (∫ t in Ioi 0, D_σ t * deriv η t) +
            (∫ t in Ioi 0, (H_tot t - H_σ + K * D_σ t) * η t) ≤
          ∫ t in Ioi 0, (3 * H_v t) * η t) ∧
        (-(∫ t in Ioi 0, C_σ t * deriv η t) +
            γ * (∫ t in Ioi 0, C_σ t * η t) +
            (∫ t in Ioi 0, (H_tot t - H_σ + K * D_σ t) * η t) ≤
          ∫ t in Ioi 0, (3 * H_v t) * η t) ∧
        (∫ t in Ioi 0, (3 * H_v t) * η t) ≤
          ∫ t in Ioi 0, ((3 / 2 : ℝ) * I_v t) * η t) := by
  intro μ_X μ ν_t μ_x D_σ H_tot H_x H_v H_σ I_v
  have hν_curve_eq : ∀ {T : ℝ} (hT : 0 ≤ T) (s : Icc 0 T),
      langevinProbabilityCurve U hU hZ hK γ hγ.le hT f hf0 hf1 s = ν_t s.1 := fun {T} hT s =>
    Subtype.ext (langevinProbabilityCurve_apply_coe U hU hZ hK γ hγ.le hT f hf0 hf1 s)
  have hμ_x_eq : ∀ {T : ℝ} (hT : 0 ≤ T) (s : Icc 0 T),
      (langevinProbabilityCurve U hU hZ hK γ hγ.le hT f hf0 hf1 s).map Prod.fst = μ_x s.1 :=
    fun {T} hT s => by rw [hν_curve_eq hT s]
  have h_opt_pt : ∀ t ∈ Ici (0 : ℝ), ∃ S : V → V, Measurable S ∧
      (μ_x t : Measure V).map S = (σ : Measure V) ∧
      (∫⁻ x : V, edist x (S x) ^ (2 : ℝ) ∂(μ_x t : Measure V)) =
        transportCost 2 (μ_x t) σ := by
    intro t ht
    let T := t + 1
    have hT : 0 < T := by linarith [show (0 : ℝ) ≤ t from ht]
    have hsub := (kinetic_evi_on_interval U hU hZ hK hμ2 hγ hT f hf0 hf1
      hinitial2 hinitialEntropy σ hσ2 hσ_ent).1
    obtain ⟨T_opt_T, hT_opt_T⟩ := hsub
    have ht_mem : t ∈ Icc 0 T := ⟨ht, by linarith⟩
    refine ⟨T_opt_T ⟨t, ht_mem⟩, ?_⟩
    have h1 := hT_opt_T ⟨t, ht_mem⟩
    dsimp only [ContinuousMap.coe_mk] at h1
    rw [hμ_x_eq hT.le ⟨t, ht_mem⟩] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · refine ⟨fun t => if ht : t ∈ Ici (0 : ℝ) then (h_opt_pt t ht).choose else id, fun t ht => ?_⟩
    dsimp only
    split_ifs
    exact (h_opt_pt t ht).choose_spec
  · intro T_opt hT_meas hT_push hT_opt C_σ
    have h_on_T : ∀ {T : ℝ} (hT : 0 < T),
        ContinuousOn D_σ (Icc 0 T) ∧
        ContinuousOn C_σ (Icc 0 T) ∧
        (∀ t ∈ Ico 0 T, HasDerivWithinAt D_σ (C_σ t) (Ici 0) t) ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt D_σ (C_σ t) t) ∧
        (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, D_σ t - D_σ s = ∫ r in s..t, C_σ r) ∧
        BoundedVariationOn C_σ (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, klDiv (ν_t t : Measure P) μ < ⊤ ∧ klDiv (μ_x t : Measure V) μ_X < ⊤) ∧
        (IntegrableOn H_tot (Ioo 0 T) volume ∧ IntegrableOn H_x (Ioo 0 T) volume ∧
          IntegrableOn H_v (Ioo 0 T) volume ∧ IntegrableOn I_v (Ioo 0 T) volume) ∧
        (∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
          (∀ t, 0 ≤ η t) →
          ((∫ t in Ioo 0 T, D_σ t * deriv (deriv η) t) -
              γ * (∫ t in Ioo 0 T, D_σ t * deriv η t) +
              (∫ t in Ioo 0 T, (H_tot t - H_σ + K * D_σ t) * η t) ≤
            ∫ t in Ioo 0 T, (3 * H_v t) * η t) ∧
          (-(∫ t in Ioo 0 T, C_σ t * deriv η t) +
              γ * (∫ t in Ioo 0 T, C_σ t * η t) +
              (∫ t in Ioo 0 T, (H_tot t - H_σ + K * D_σ t) * η t) ≤
            ∫ t in Ioo 0 T, (3 * H_v t) * η t) ∧
          (∫ t in Ioo 0 T, (3 * H_v t) * η t) ≤
            ∫ t in Ioo 0 T, ((3 / 2 : ℝ) * I_v t) * η t) := by
      intro T hT
      have hsub := (kinetic_evi_on_interval U hU hZ hK hμ2 hγ hT f hf0 hf1
        hinitial2 hinitialEntropy σ hσ2 hσ_ent).2
        (fun s : Icc 0 T => T_opt s.1)
        (fun s => hT_meas s.1 s.2.1)
        (fun s => by dsimp only [ContinuousMap.coe_mk]; rw [hμ_x_eq hT.le s]; exact hT_push s.1 s.2.1)
        (fun s => by dsimp only [ContinuousMap.coe_mk]; rw [hμ_x_eq hT.le s]; exact hT_opt s.1 s.2.1)
      obtain ⟨hD_cont, hC_cont, hD_dwithin, hD_deriv, hD_ftc, hC_bv, hkl_all, hInt_all, _, hdist⟩ :=
        hsub
      let ν_T := langevinProbabilityCurve U hU hZ hK γ hγ.le hT.le f hf0 hf1
      let D_T : Icc 0 T → ℝ := fun t => (1 / 2 : ℝ) * (transportCost 2 ((ν_T t).map Prod.fst) σ).toReal
      let D_ext : ℝ → ℝ := fun t => D_T (projIcc 0 T hT.le t)
      let C_T : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t.1 z.1⟫ ∂(ν_T t : Measure P)
      let C_ext : ℝ → ℝ := fun t => C_T (projIcc 0 T hT.le t)
      let H_tot_T : Icc 0 T → ℝ := fun t => (klDiv (ν_T t : Measure P) μ).toReal
      let H_x_T : Icc 0 T → ℝ := fun t => (klDiv ((ν_T t).map Prod.fst : Measure V) μ_X).toReal
      let H_v_T : Icc 0 T → ℝ := fun t => H_tot_T t - H_x_T t
      let H_tot_ext : ℝ → ℝ := fun t => H_tot_T (projIcc 0 T hT.le t)
      let H_x_ext : ℝ → ℝ := fun t => H_x_T (projIcc 0 T hT.le t)
      let H_v_ext : ℝ → ℝ := fun t => H_v_T (projIcc 0 T hT.le t)
      let I_v_T : ℝ → ℝ := fun t =>
        (velocityFisherInformation U hZ
          ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT.le t).1 f : P → ℝ))
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT.le t).1 hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT.le t).1 f).trans hf1)).toReal
      have hD_eq : ∀ r ∈ Icc 0 T, D_ext r = D_σ r := fun r hr => by
        dsimp only [D_ext, D_T, D_σ]
        rw [projIcc_of_mem hT.le hr, hμ_x_eq hT.le ⟨r, hr⟩]
      have hC_eq : ∀ r ∈ Icc 0 T, C_ext r = C_σ r := fun r hr => by
        dsimp only [C_ext, C_T, C_σ]
        rw [projIcc_of_mem hT.le hr, hν_curve_eq hT.le ⟨r, hr⟩]
      have hHtot_eq : ∀ r ∈ Icc 0 T, H_tot_ext r = H_tot r := fun r hr => by
        dsimp only [H_tot_ext, H_tot_T, H_tot]
        rw [projIcc_of_mem hT.le hr, hν_curve_eq hT.le ⟨r, hr⟩]
      have hHx_eq : ∀ r ∈ Icc 0 T, H_x_ext r = H_x r := fun r hr => by
        dsimp only [H_x_ext, H_x_T, H_x]
        rw [projIcc_of_mem hT.le hr, hμ_x_eq hT.le ⟨r, hr⟩]
      have hHv_eq : ∀ r ∈ Icc 0 T, H_v_ext r = H_v r := fun r hr =>
        congrArg₂ (· - ·) (hHtot_eq r hr) (hHx_eq r hr)
      have hIv_eq : ∀ r ∈ Icc 0 T, I_v_T r = I_v r := fun r hr => by
        have hpr : (projIcc 0 T hT.le r : ℝ) = r := by rw [projIcc_of_mem hT.le hr]
        exact congrArg ENNReal.toReal
          (velocityFisherInformation_congr_ae U hZ _ _ _ hU _ _
            (Eventually.of_forall fun z => by rw [hpr]))
      have hD_dwithin' : ∀ t ∈ Icc 0 T, HasDerivWithinAt D_ext (C_ext t) (Icc 0 T) t := hD_dwithin
      have hD_deriv' : ∀ t ∈ Ioo 0 T, HasDerivAt D_ext (C_ext t) t := hD_deriv
      have hD_ftc' : ∀ s t : Icc 0 T, D_T t - D_T s = ∫ r in s.1..t.1, C_ext r := hD_ftc
      have hC_bv' : BoundedVariationOn C_ext (Icc 0 T) := hC_bv
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · exact (hD_cont.comp continuous_projIcc).continuousOn.congr (fun r hr => (hD_eq r hr).symm)
      · exact (hC_cont.comp continuous_projIcc).continuousOn.congr (fun r hr => (hC_eq r hr).symm)
      · intro t ht
        have h1 : HasDerivWithinAt D_ext (C_σ t) (Icc 0 T) t := by
          simpa only [hC_eq t ⟨ht.1, ht.2.le⟩] using hD_dwithin' t ⟨ht.1, ht.2.le⟩
        have h_ico_mem : Ico (0 : ℝ) T ∈ 𝓝[Ici (0 : ℝ)] t :=
          inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2)
        have h_icc_mem : Icc (0 : ℝ) T ∈ 𝓝[Ici (0 : ℝ)] t :=
          mem_of_superset h_ico_mem (fun _ hx => ⟨hx.1, hx.2.le⟩)
        have h_nhds : 𝓝[Ici (0 : ℝ)] t = 𝓝[Icc 0 T] t :=
          le_antisymm (le_inf inf_le_left (le_principal_iff.mpr h_icc_mem))
            (nhdsWithin_mono t Icc_subset_Ici_self)
        have h2 : HasDerivWithinAt D_ext (C_σ t) (Ici 0) t := by
          change HasFDerivWithinAt D_ext (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (C_σ t)) (Ici 0) t
          rw [HasFDerivWithinAt, h_nhds]
          exact h1
        have hev : D_ext =ᶠ[𝓝[Ici 0] t] D_σ := by
          filter_upwards [h_ico_mem] with x hx
          exact hD_eq x ⟨hx.1, hx.2.le⟩
        exact h2.congr_of_eventuallyEq hev.symm (hD_eq t ⟨ht.1, ht.2.le⟩).symm
      · intro t ht
        have h1 : HasDerivAt D_ext (C_σ t) t := by
          simpa only [hC_eq t (Ioo_subset_Icc_self ht)] using hD_deriv' t ht
        have hev : D_ext =ᶠ[𝓝 t] D_σ := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
          exact hD_eq x (Ioo_subset_Icc_self hx)
        exact h1.congr_of_eventuallyEq hev.symm
      · intro s hs t ht
        have hftc := hD_ftc' ⟨s, hs⟩ ⟨t, ht⟩
        have hp_s : projIcc 0 T hT.le s = ⟨s, hs⟩ := projIcc_of_mem hT.le hs
        have hp_t : projIcc 0 T hT.le t = ⟨t, ht⟩ := projIcc_of_mem hT.le ht
        have hD_s : D_T ⟨s, hs⟩ = D_σ s := by simpa only [D_ext, hp_s] using hD_eq s hs
        have hD_t : D_T ⟨t, ht⟩ = D_σ t := by simpa only [D_ext, hp_t] using hD_eq t ht
        have h_int_eq : (∫ r in s..t, C_ext r) = ∫ r in s..t, C_σ r := by
          refine intervalIntegral.integral_congr fun r hr => ?_
          exact hC_eq r (uIcc_subset_Icc hs ht hr)
        rw [hD_t, hD_s, h_int_eq] at hftc
        exact hftc
      · exact boundedVariationOn_congr_evi hC_bv' (fun r hr => (hC_eq r hr).symm)
      · intro t ht
        have hkl := hkl_all ⟨t, ht⟩
        change klDiv (ν_T ⟨t, ht⟩ : Measure P) μ ≠ ⊤ ∧
          klDiv ((ν_T ⟨t, ht⟩).map Prod.fst : Measure V) μ_X ≠ ⊤ at hkl
        rw [hν_curve_eq hT.le ⟨t, ht⟩] at hkl
        exact ⟨hkl.1.lt_top, hkl.2.lt_top⟩
      · exact (hInt_all.1.congr_fun (fun r hr => hHtot_eq r (Ioo_subset_Icc_self hr)) measurableSet_Ioo)
      · exact (hInt_all.2.1.congr_fun (fun r hr => hHx_eq r (Ioo_subset_Icc_self hr)) measurableSet_Ioo)
      · exact (hInt_all.2.2.1.congr_fun (fun r hr => hHv_eq r (Ioo_subset_Icc_self hr)) measurableSet_Ioo)
      · exact (hInt_all.2.2.2.congr_fun (fun r hr => hIv_eq r (Ioo_subset_Icc_self hr)) measurableSet_Ioo)
      · intro η hη_cd hη_supp hη_sub hη_nn
        obtain ⟨h1_e, h2_e, h3_e⟩ := hdist η hη_cd hη_supp hη_sub hη_nn
        change (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t) -
              γ * (∫ t in Ioo 0 T, D_ext t * deriv η t) +
              (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
            ∫ t in Ioo 0 T, (3 * H_v_ext t) * η t at h1_e
        change -(∫ t in Ioo 0 T, C_ext t * deriv η t) +
              γ * (∫ t in Ioo 0 T, C_ext t * η t) +
              (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) ≤
            ∫ t in Ioo 0 T, (3 * H_v_ext t) * η t at h2_e
        change (∫ t in Ioo 0 T, (3 * H_v_ext t) * η t) ≤
            ∫ t in Ioo 0 T, ((3 / 2 : ℝ) * I_v_T t) * η t at h3_e
        have hrew1 : (∫ t in Ioo 0 T, D_ext t * deriv (deriv η) t) =
            ∫ t in Ioo 0 T, D_σ t * deriv (deriv η) t :=
          setIntegral_congr_fun measurableSet_Ioo fun t ht => by
            rw [hD_eq t (Ioo_subset_Icc_self ht)]
        have hrew2 : (∫ t in Ioo 0 T, D_ext t * deriv η t) =
            ∫ t in Ioo 0 T, D_σ t * deriv η t :=
          setIntegral_congr_fun measurableSet_Ioo fun t ht => by
            rw [hD_eq t (Ioo_subset_Icc_self ht)]
        have hrew3 : (∫ t in Ioo 0 T, (H_tot_ext t - H_σ + K * D_ext t) * η t) =
            ∫ t in Ioo 0 T, (H_tot t - H_σ + K * D_σ t) * η t :=
          setIntegral_congr_fun measurableSet_Ioo fun t ht => by
            have ht_icc := Ioo_subset_Icc_self ht
            rw [hHtot_eq t ht_icc, hD_eq t ht_icc]
        have hrew4 : (∫ t in Ioo 0 T, (3 * H_v_ext t) * η t) =
            ∫ t in Ioo 0 T, (3 * H_v t) * η t :=
          setIntegral_congr_fun measurableSet_Ioo fun t ht => by
            rw [hHv_eq t (Ioo_subset_Icc_self ht)]
        have hrew5 : (∫ t in Ioo 0 T, C_ext t * deriv η t) =
            ∫ t in Ioo 0 T, C_σ t * deriv η t :=
          setIntegral_congr_fun measurableSet_Ioo fun t ht => by
            rw [hC_eq t (Ioo_subset_Icc_self ht)]
        have hrew6 : (∫ t in Ioo 0 T, C_ext t * η t) =
            ∫ t in Ioo 0 T, C_σ t * η t :=
          setIntegral_congr_fun measurableSet_Ioo fun t ht => by
            rw [hC_eq t (Ioo_subset_Icc_self ht)]
        have hrew7 : (∫ t in Ioo 0 T, ((3 / 2 : ℝ) * I_v_T t) * η t) =
            ∫ t in Ioo 0 T, ((3 / 2 : ℝ) * I_v t) * η t :=
          setIntegral_congr_fun measurableSet_Ioo fun t ht => by
            rw [hIv_eq t (Ioo_subset_Icc_self ht)]
        rw [hrew1, hrew2, hrew3, hrew4] at h1_e
        rw [hrew5, hrew6, hrew3, hrew4] at h2_e
        rw [hrew4, hrew7] at h3_e
        exact ⟨h1_e, h2_e, h3_e⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have h_on := (h_on_T (T := t + 1) (by linarith [show (0 : ℝ) ≤ t from ht])).1
      have hc_within : ContinuousWithinAt D_σ (Icc 0 (t + 1)) t :=
        h_on t ⟨ht, by linarith⟩
      have h_ico_mem : Ico (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
        inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by linarith : t < t + 1))
      have h_icc_mem : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
        mem_of_superset h_ico_mem (fun _ hx => ⟨hx.1, hx.2.le⟩)
      rw [ContinuousWithinAt, show 𝓝[Ici (0 : ℝ)] t = 𝓝[Icc 0 (t + 1)] t from
        le_antisymm (le_inf inf_le_left (le_principal_iff.mpr h_icc_mem))
          (nhdsWithin_mono t Icc_subset_Ici_self)]
      exact hc_within
    · intro t ht
      have h_on := (h_on_T (T := t + 1) (by linarith [show (0 : ℝ) ≤ t from ht])).2.1
      have hc_within : ContinuousWithinAt C_σ (Icc 0 (t + 1)) t :=
        h_on t ⟨ht, by linarith⟩
      have h_ico_mem : Ico (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
        inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by linarith : t < t + 1))
      have h_icc_mem : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
        mem_of_superset h_ico_mem (fun _ hx => ⟨hx.1, hx.2.le⟩)
      rw [ContinuousWithinAt, show 𝓝[Ici (0 : ℝ)] t = 𝓝[Icc 0 (t + 1)] t from
        le_antisymm (le_inf inf_le_left (le_principal_iff.mpr h_icc_mem))
          (nhdsWithin_mono t Icc_subset_Ici_self)]
      exact hc_within
    · intro t ht
      exact (h_on_T (T := t + 1) (by linarith [show (0 : ℝ) ≤ t from ht])).2.2.1 t ⟨ht, by linarith⟩
    · intro t ht
      exact (h_on_T (T := t + 1) (by linarith [show (0 : ℝ) < t from ht])).2.2.2.1 t ⟨ht, by linarith⟩
    · intro s hs t ht
      let T := max s t + 1
      have hT : 0 < T := by linarith [show (0 : ℝ) ≤ s from hs, le_max_left s t]
      exact (h_on_T (T := T) hT).2.2.2.2.1
        s ⟨hs, by linarith [le_max_left s t]⟩
        t ⟨ht, by linarith [le_max_right s t]⟩
    · intro T hT
      have h_bv := (h_on_T (T := max T 1) (by positivity)).2.2.2.2.2.1
      exact h_bv.mono (Icc_subset_Icc_right (le_max_left T 1))
    · intro t ht
      exact (h_on_T (T := t + 1) (by linarith [show (0 : ℝ) ≤ t from ht])).2.2.2.2.2.2.1
        t ⟨ht, by linarith⟩
    · intro T hT
      have hInt := (h_on_T (T := max T 1) (by positivity)).2.2.2.2.2.2.2.1
      have hsub : Ioo 0 T ⊆ Ioo 0 (max T 1) := Ioo_subset_Ioo_right (le_max_left T 1)
      exact ⟨hInt.1.mono_set hsub, hInt.2.1.mono_set hsub,
        hInt.2.2.1.mono_set hsub, hInt.2.2.2.mono_set hsub⟩
    · intro η hη_cd hη_supp hη_sub hη_nn
      obtain ⟨M, hM⟩ := hη_supp.isCompact.bddAbove
      let T : ℝ := max M 0 + 1
      have hT : 0 < T := by positivity
      have hη_sub_T : tsupport η ⊆ Ioo 0 T := fun t ht =>
        ⟨hη_sub ht, lt_of_le_of_lt (hM ht) (by linarith [le_max_left M 0])⟩
      obtain ⟨h1_T, h2_T, h3_T⟩ :=
        (h_on_T (T := T) hT).2.2.2.2.2.2.2.2 η hη_cd hη_supp hη_sub_T hη_nn
      have hdd_sub : tsupport (deriv (deriv η)) ⊆ Ioo 0 T :=
        tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hη_sub_T)
      have hd_sub : tsupport (deriv η) ⊆ Ioo 0 T :=
        tsupport_deriv_subset.trans hη_sub_T
      rw [← setIntegral_Ioi_eq_setIntegral_Ioo D_σ (deriv (deriv η)) hdd_sub,
        ← setIntegral_Ioi_eq_setIntegral_Ioo D_σ (deriv η) hd_sub,
        ← setIntegral_Ioi_eq_setIntegral_Ioo (fun t => H_tot t - H_σ + K * D_σ t) η hη_sub_T,
        ← setIntegral_Ioi_eq_setIntegral_Ioo (fun t => 3 * H_v t) η hη_sub_T] at h1_T
      rw [← setIntegral_Ioi_eq_setIntegral_Ioo C_σ (deriv η) hd_sub,
        ← setIntegral_Ioi_eq_setIntegral_Ioo C_σ η hη_sub_T,
        ← setIntegral_Ioi_eq_setIntegral_Ioo (fun t => H_tot t - H_σ + K * D_σ t) η hη_sub_T,
        ← setIntegral_Ioi_eq_setIntegral_Ioo (fun t => 3 * H_v t) η hη_sub_T] at h2_T
      rw [← setIntegral_Ioi_eq_setIntegral_Ioo (fun t => 3 * H_v t) η hη_sub_T,
        ← setIntegral_Ioi_eq_setIntegral_Ioo (fun t => (3 / 2 : ℝ) * I_v t) η hη_sub_T] at h3_T
      exact ⟨h1_T, h2_T, h3_T⟩

end KineticEVI

end SpaceTimeHWI.Kinetic

end
