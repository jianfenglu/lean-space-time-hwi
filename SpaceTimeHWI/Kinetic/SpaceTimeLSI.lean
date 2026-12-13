/-
Li--Lu, arXiv:2611.04831v2, Corollary 5.1 (`cor:boundary-lsi`) and
Theorem 5.2 (`thm:long-lsi`): space-time logarithmic Sobolev inequalities.
-/
module

public import SpaceTimeHWI.Kinetic.SpaceTimeHWI
public import SpaceTimeHWI.Algebra.Quadratic
public import SpaceTimeHWI.Algebra.Partition
public import SpaceTimeHWI.Kinetic.SpaceTimeEntropy
public import SpaceTimeHWI.Probability.ConditionalGaussianHWI
public import SpaceTimeHWI.Analysis.TimeCutoff
import SpaceTimeHWI.Kinetic.EntropyOscillation
import SpaceTimeHWI.Kinetic.EntropyChainAssembly
import SpaceTimeHWI.Kinetic.GibbsFisherCurve
import SpaceTimeHWI.Kinetic.GibbsJointFields
import SpaceTimeHWI.Kinetic.GibbsSourceCurrent
import SpaceTimeHWI.Probability.Gibbs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space-time logarithmic Sobolev inequalities (Corollary 5.1 and Theorem 5.2)

This module proves the two space-time LSI results of Section 5 of Li--Lu
(`arXiv:2611.04831v2`):

1. `space_time_lsi_nonpositive_boundary_pos` and
   `space_time_lsi_nonpositive_boundary_semiconvex`, combined in
   `space_time_lsi_nonpositive_boundary` (**Corollary 5.1**, `cor:boundary-lsi`):
   when `C_{μ_X}(g_0) ≤ C_{μ_X}(g_T)`, positive curvature `K > 0` gives
   `Ent_{μ_T}(g) ≤ (1 / (2K)) A_T(g) + (3/2) I_{v,T}(g)`, while semiconvexity
   `K ≤ 0` together with Talagrand `T_2(ρ)` and `α = 1 + K / ρ > 0` gives both
   the sharp quadratic bound and its linear relaxation.
2. `ae_abs_current_le_sqrt_transportCost_mul_fisher`: pointwise a.e. bound
   `|C_{μ_X}(g_t)| ≤ W_2(q_t μ_X, μ_X) √I_v(g_t)`.
3. `subinterval_entropy_oscillation`: oscillation of `t ↦ Ent_μ(g_t)` about its
   average on any closed subinterval `[a, b] ⊆ [0, T]`.
4. `window_lsi_of_length_lt` and `space_time_lsi_boundary_free`
   (**Theorem 5.2**, `thm:long-lsi`): boundary-free space-time LSI on every
   interval `(0, T)` with a universal constant `C > 0` and optimal `T⁻²`
   short-time scaling.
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

/-- Young's inequality in quadratic-root form: `√(u * v) ≤ (α / 4) * u + v / α`
for `α > 0`, `u ≥ 0`, `v ≥ 0`. -/
private lemma sqrt_mul_le_quarter_add_div {α u v : ℝ} (hα : 0 < α) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u * v) ≤ (α / 4 : ℝ) * u + v / α := by
  have hsq : 0 ≤ (Real.sqrt (α / 4 * u) - Real.sqrt (v / α)) ^ 2 := sq_nonneg _
  have hprod : Real.sqrt (α / 4 * u) * Real.sqrt (v / α) = Real.sqrt (u * v) / 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : α / 4 * u * (v / α) = (u * v) / 4 := by
      field_simp [hα.ne']
    rw [heq, Real.sqrt_div (mul_nonneg hu hv), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_assoc, hprod] at hsq
  linarith

/-- AM-GM bound `L * √(J * I) ≤ J / ρ + I` whenever `0 ≤ L ≤ 2 / √ρ`, `ρ > 0`, `J ≥ 0`, `I ≥ 0`. -/
private lemma mul_sqrt_mul_le_div_add {L ρ J I : ℝ} (_hL0 : 0 ≤ L) (hρ : 0 < ρ)
    (hL : L ≤ 2 / Real.sqrt ρ) (hJ : 0 ≤ J) (hI : 0 ≤ I) :
    L * Real.sqrt (J * I) ≤ J / ρ + I := by
  have hsqρ : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have h1 : L * Real.sqrt (J * I) ≤ (2 / Real.sqrt ρ) * Real.sqrt (J * I) :=
    mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _)
  have h2 : (2 / Real.sqrt ρ) * Real.sqrt (J * I) = 2 * (Real.sqrt (J / ρ) * Real.sqrt I) := by
    rw [Real.sqrt_mul hJ, Real.sqrt_div hJ]
    field_simp [hsqρ.ne']
  have h3 : 2 * (Real.sqrt (J / ρ) * Real.sqrt I) ≤ J / ρ + I := by
    have hsq : 0 ≤ (Real.sqrt (J / ρ) - Real.sqrt I) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt (div_nonneg hJ hρ.le), Real.sq_sqrt hI] at hsq
    linarith
  exact h1.trans (h2 ▸ h3)

private lemma window_shifted_time_cutoff
    {χ : ℝ → ℝ} {C_cut : ℝ}
    (hχ_rescale : ∀ L : ℝ, 0 < L →
      ContDiff ℝ ∞ (timeRescale L χ) ∧ HasCompactSupport (timeRescale L χ) ∧
      tsupport (timeRescale L χ) ⊆ Set.Ioo 0 L ∧
      (∀ t, 0 ≤ timeRescale L χ t ∧ timeRescale L χ t ≤ C_cut / L) ∧
      Integrable (timeRescale L χ) ∧
      (∫ t in Set.Ioo 0 L, timeRescale L χ t) = 1 ∧
      Integrable (fun t => (timeRescale L χ t) ^ 2) ∧
      Integrable (fun t => (deriv (timeRescale L χ) t) ^ 2) ∧
      (∫ t in Set.Ioo 0 L, (timeRescale L χ t) ^ 2) ≤ C_cut / L ∧
      (∫ t in Set.Ioo 0 L, (deriv (timeRescale L χ) t) ^ 2) ≤ C_cut / L ^ 3)
    {a b : ℝ} (hab : a < b) :
    let L := b - a
    let η : ℝ → ℝ := fun t => timeRescale L χ (t - a)
    ContDiff ℝ ∞ η ∧ ContDiff ℝ 2 η ∧ tsupport η ⊆ Ioo a b ∧ HasCompactSupport η ∧
    (∀ t, 0 ≤ η t ∧ η t ≤ C_cut / L) ∧
    (∀ t ∉ Ioo a b, η t = 0) ∧ (∀ t ∉ Ioo a b, deriv η t = 0) ∧
    (∫ t in Ioo a b, η t) = 1 ∧
    (∫ t in Ioo a b, η t ^ 2) ≤ C_cut / L ∧
    (∫ t in Ioo a b, deriv η t ^ 2) ≤ C_cut / L ^ 3 ∧
    IntegrableOn (fun t => η t ^ 2) (Ioo a b) volume ∧
    Continuous (fun t => deriv η t) ∧
    IntegrableOn (fun t => deriv η t ^ 2) (Ioo a b) volume ∧
    ∃ M_d : ℝ, 0 ≤ M_d ∧ ∀ t ∈ Ioo a b, |deriv η t| ≤ M_d := by
  intro L η
  have hL_pos : 0 < L := sub_pos.mpr hab
  obtain ⟨hrc_cd, _hrc_hc, hrc_ts, hrc_bd, _hrc_int, hrc_mass, _hrc_sq_int, _hrc_dsq_int,
    hrc_sq_bd, hrc_dsq_bd⟩ := hχ_rescale L hL_pos
  have hη_cd : ContDiff ℝ ∞ η := hrc_cd.comp (contDiff_id.sub contDiff_const)
  have hη_cd2 : ContDiff ℝ 2 η := hη_cd.of_le (by simp)
  have hη_ts_ab : tsupport η ⊆ Ioo a b := by
    refine (tsupport_comp_subset_preimage (timeRescale L χ)
      (continuous_id.sub continuous_const)).trans fun t ht => ?_
    have h1 := hrc_ts ht
    change t - a ∈ Ioo 0 L at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hη_hc : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
      ((subset_tsupport η).trans (hη_ts_ab.trans Ioo_subset_Icc_self))
  have hη_bd (t : ℝ) : 0 ≤ η t ∧ η t ≤ C_cut / L := hrc_bd (t - a)
  have hη_deriv_eq (t : ℝ) : deriv η t = deriv (timeRescale L χ) (t - a) := by
    have hd1 : HasDerivAt (fun s => s - a) 1 t := (hasDerivAt_id t).sub_const a
    have hd2 : HasDerivAt (timeRescale L χ) (deriv (timeRescale L χ) (t - a)) (t - a) :=
      (hrc_cd.differentiable (by simp)).differentiableAt.hasDerivAt
    exact (hd2.comp t hd1).deriv.trans (mul_one _)
  have hη_zero {t : ℝ} (ht : t ∉ Ioo a b) : η t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => ht (hη_ts_ab h)
  have hdη_zero {t : ℝ} (ht : t ∉ Ioo a b) : deriv η t = 0 := by
    rw [hη_deriv_eq]
    exact deriv_of_notMem_tsupport fun h => ht (by
      have h1 := hrc_ts h; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
  have hη_mass : (∫ t in Ioo a b, η t) = 1 := by
    have heq : (∫ t in Ioo a b, η t) = ∫ t in Ioo 0 L, timeRescale L χ t := by
      have h1 : (∫ t in Ioo a b, η t) = ∫ t : ℝ, η t :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hη_zero ht
      have h2 : (∫ t in Ioo 0 L, timeRescale L χ t) = ∫ t : ℝ, timeRescale L χ t :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
          image_eq_zero_of_notMem_tsupport fun h => ht (hrc_ts h)
      rw [h1, h2]
      exact integral_sub_right_eq_self (timeRescale L χ) a
    rw [heq, hrc_mass]
  have hη_sq_bd : (∫ t in Ioo a b, η t ^ 2) ≤ C_cut / L := by
    have heq : (∫ t in Ioo a b, η t ^ 2) = ∫ t in Ioo 0 L, timeRescale L χ t ^ 2 := by
      have h1 : (∫ t in Ioo a b, η t ^ 2) = ∫ t : ℝ, η t ^ 2 :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [hη_zero ht, zero_pow (by decide)]
      have h2 : (∫ t in Ioo 0 L, timeRescale L χ t ^ 2) = ∫ t : ℝ, timeRescale L χ t ^ 2 :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
          rw [image_eq_zero_of_notMem_tsupport fun h => ht (hrc_ts h), zero_pow (by decide)]
      rw [h1, h2]
      exact integral_sub_right_eq_self (fun t => timeRescale L χ t ^ 2) a
    rw [heq]; exact hrc_sq_bd
  have hdη_sq_bd : (∫ t in Ioo a b, deriv η t ^ 2) ≤ C_cut / L ^ 3 := by
    have heq : (∫ t in Ioo a b, deriv η t ^ 2) = ∫ t in Ioo 0 L, deriv (timeRescale L χ) t ^ 2 := by
      have h1 : (∫ t in Ioo a b, deriv η t ^ 2) = ∫ t : ℝ, deriv η t ^ 2 :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [hdη_zero ht, zero_pow (by decide)]
      have h2 : (∫ t in Ioo 0 L, deriv (timeRescale L χ) t ^ 2) =
          ∫ t : ℝ, deriv (timeRescale L χ) t ^ 2 :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
          rw [deriv_of_notMem_tsupport fun h => ht (hrc_ts h), zero_pow (by decide)]
      rw [h1, h2]
      have hfun : (fun t => deriv η t ^ 2) = fun t => deriv (timeRescale L χ) (t - a) ^ 2 := by
        funext t; rw [hη_deriv_eq]
      rw [hfun]
      exact integral_sub_right_eq_self (fun t => deriv (timeRescale L χ) t ^ 2) a
    rw [heq]; exact hrc_dsq_bd
  have hη_sq_int : IntegrableOn (fun t => η t ^ 2) (Ioo a b) volume :=
    (hη_cd.continuous.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hdη_cont : Continuous (fun t => deriv η t) := hη_cd.continuous_deriv (by simp)
  have hdη_sq_int : IntegrableOn (fun t => deriv η t ^ 2) (Ioo a b) volume :=
    (hdη_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  obtain ⟨M_d, hM_d⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hdη_cont.abs.continuousOn
  have hdη_bd (t : ℝ) (ht : t ∈ Ioo a b) : |deriv η t| ≤ max M_d 0 :=
    (hM_d ⟨t, Ioo_subset_Icc_self ht, rfl⟩).trans (le_max_left _ _)
  exact ⟨hη_cd, hη_cd2, hη_ts_ab, hη_hc, hη_bd, fun _ ht => hη_zero ht, fun _ ht => hdη_zero ht,
    hη_mass, hη_sq_bd, hdη_sq_bd, hη_sq_int, hdη_cont, hdη_sq_int,
    ⟨max M_d 0, le_max_right _ _, hdη_bd⟩⟩

private lemma window_cauchy_schwarz_sqrt_bound
    {a b M_L ρ_T2 B_sq L F_avg K_bound : ℝ}
    (hM_nn : 0 ≤ M_L) (hρ_T2 : 0 < ρ_T2) (hL_pos : 0 < L) (hF_nn : 0 ≤ F_avg)
    {Wx_sq G F ψ : ℝ → ℝ}
    (hWx_nn : ∀ t, 0 ≤ Wx_sq t) (hF_pt_nn : ∀ t, 0 ≤ F t)
    (hWx_int : IntegrableOn Wx_sq (Ioo a b) volume)
    (hF_int : IntegrableOn F (Ioo a b) volume)
    (hGψ_int : IntegrableOn (fun t => G t * ψ t) (Ioo a b) volume)
    (hψ_sm : AEStronglyMeasurable ψ (volume.restrict (Ioo a b)))
    (hψ_sq_int : IntegrableOn (fun t => ψ t ^ 2) (Ioo a b) volume)
    {M_ψ : ℝ} (hψ_bd : ∀ t ∈ Ioo a b, |ψ t| ≤ M_ψ)
    (hψ_sq_bd : (∫ t in Ioo a b, ψ t ^ 2) ≤ B_sq)
    (hWx_ML : ∀ᵐ t ∂volume.restrict (Ioo a b), Wx_sq t ≤ (2 / ρ_T2) * M_L)
    (hG_bd : ∀ᵐ t ∂volume.restrict (Ioo a b), |G t| ≤ Real.sqrt (Wx_sq t) * Real.sqrt (F t))
    (hF_eq : (∫ t in Ioo a b, F t) = L * F_avg)
    (hK_eq : (2 / ρ_T2 * M_L) * B_sq * (L * F_avg) = M_L * K_bound) :
    (∫ t in Ioo a b, G t * ψ t) ≤ Real.sqrt (M_L * K_bound) := by
  let p : ℝ → ℝ := fun t => Real.sqrt (Wx_sq t) * |ψ t|
  let q : ℝ → ℝ := fun t => Real.sqrt (F t)
  have hp0 (t : ℝ) : 0 ≤ p t := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hq0 (t : ℝ) : 0 ≤ q t := Real.sqrt_nonneg _
  have hp_sm : AEStronglyMeasurable p (volume.restrict (Ioo a b)) :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hWx_int.aestronglyMeasurable).mul
      (continuous_abs.comp_aestronglyMeasurable hψ_sm)
  have hq_sm : AEStronglyMeasurable q (volume.restrict (Ioo a b)) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hF_int.aestronglyMeasurable
  have hp2_int : IntegrableOn (fun t => p t ^ 2) (Ioo a b) volume := by
    refine (hWx_int.const_mul (M_ψ ^ 2)).mono' (hp_sm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [p]
    rw [mul_pow, Real.sq_sqrt (hWx_nn t), sq_abs, mul_comm]
    have hsq_le : ψ t ^ 2 ≤ M_ψ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hψ_bd t ht) 2
    exact mul_le_mul_of_nonneg_right hsq_le (hWx_nn t)
  have hq2_int : IntegrableOn (fun t => q t ^ 2) (Ioo a b) volume :=
    hF_int.congr (Eventually.of_forall fun t => (Real.sq_sqrt (hF_pt_nn t)).symm)
  obtain ⟨hpq_int, hcs⟩ := integral_mul_le_sqrt_mul_sqrt_gen hp0 hq0 hp_sm hq_sm hp2_int hq2_int
  have hp2_le : (∫ t in Ioo a b, p t ^ 2) ≤ (2 / ρ_T2 * M_L) * B_sq := by
    have hpt : ∀ᵐ t ∂volume.restrict (Ioo a b), p t ^ 2 ≤ (2 / ρ_T2 * M_L) * ψ t ^ 2 := by
      filter_upwards [hWx_ML] with t hW
      dsimp only [p]
      rw [mul_pow, Real.sq_sqrt (hWx_nn t), sq_abs]
      exact mul_le_mul_of_nonneg_right hW (sq_nonneg _)
    have hle := integral_mono_ae hp2_int (hψ_sq_int.const_mul (2 / ρ_T2 * M_L)) hpt
    rw [integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hψ_sq_bd (by positivity : 0 ≤ 2 / ρ_T2 * M_L))
  have hq2_eq : (∫ t in Ioo a b, q t ^ 2) = L * F_avg := by
    rw [integral_congr_ae (Eventually.of_forall fun t => Real.sq_sqrt (hF_pt_nn t))]
    exact hF_eq
  have hint_le : (∫ t in Ioo a b, G t * ψ t) ≤ ∫ t in Ioo a b, p t * q t := by
    refine integral_mono_ae hGψ_int hpq_int ?_
    filter_upwards [hG_bd] with t hGt
    have h1 : G t * ψ t ≤ |G t| * |ψ t| :=
      (le_abs_self _).trans_eq (abs_mul (G t) (ψ t))
    have h2 : |G t| * |ψ t| ≤ p t * q t := by
      calc
        |G t| * |ψ t| ≤ (Real.sqrt (Wx_sq t) * Real.sqrt (F t)) * |ψ t| :=
          mul_le_mul_of_nonneg_right hGt (abs_nonneg _)
        _ = p t * q t := by dsimp only [p, q]; ring
    exact h1.trans h2
  have hprod_le : Real.sqrt (∫ t in Ioo a b, p t ^ 2) * Real.sqrt (∫ t in Ioo a b, q t ^ 2) ≤
      Real.sqrt (M_L * K_bound) := by
    rw [hq2_eq, ← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    exact (mul_le_mul_of_nonneg_right hp2_le (mul_nonneg hL_pos.le hF_nn)).trans_eq hK_eq
  exact hint_le.trans (hcs.trans hprod_le)

private lemma window_lsi_algebra_bound
    {C_cut L ρ_T2 K E_L J_L I_L A_lhs A_vel A_ctrl A_C : ℝ}
    (hC_cut : 0 < C_cut) (hL_pos : 0 < L) (hρ_T2 : 0 < ρ_T2)
    (hK : K ≤ 0) (hα : 0 < 1 + K / ρ_T2)
    (hL_lt : L < 2 / Real.sqrt ρ_T2)
    (hE_nn : 0 ≤ E_L) (hJ_nn : 0 ≤ J_L) (hI_nn : 0 ≤ I_L)
    (htest : (-A_C) + A_lhs ≤ A_vel + A_ctrl)
    (hlow_KD : (1 + K / ρ_T2) * (E_L - L * Real.sqrt (J_L * I_L)) ≤ A_lhs)
    (hup_vel : A_vel ≤ (3 / 2 : ℝ) * C_cut * I_L)
    (hup_Ctrl : A_ctrl ≤ Real.sqrt ((E_L + L * Real.sqrt (J_L * I_L)) * (2 * C_cut * J_L / ρ_T2)))
    (hup_C : A_C ≤ Real.sqrt ((E_L + L * Real.sqrt (J_L * I_L)) * (2 * C_cut * I_L / (ρ_T2 * L ^ 2)))) :
    E_L ≤ ((3 + 7 * C_cut) / (1 + K / ρ_T2) ^ 2) *
      (max 1 (1 / (ρ_T2 * L ^ 2)) * I_L + ρ_T2⁻¹ * J_L) := by
  let α : ℝ := 1 + K / ρ_T2
  let osc_L : ℝ := L * Real.sqrt (J_L * I_L)
  let M_L : ℝ := E_L + osc_L
  have hosc_nn : 0 ≤ osc_L := mul_nonneg hL_pos.le (Real.sqrt_nonneg _)
  have hM_nn : 0 ≤ M_L := add_nonneg hE_nn hosc_nn
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    linarith [div_nonpos_of_nonpos_of_nonneg hK hρ_T2.le]
  have hy1 := sqrt_mul_le_quarter_add_div hα hM_nn (by positivity : 0 ≤ 2 * C_cut * J_L / ρ_T2)
  have hy2 := sqrt_mul_le_quarter_add_div hα hM_nn
    (by positivity : 0 ≤ 2 * C_cut * I_L / (ρ_T2 * L ^ 2))
  have hcombined : (α / 2 : ℝ) * E_L ≤
      (3 * α / 2 : ℝ) * osc_L +
        (3 / 2 : ℝ) * C_cut * I_L +
        (2 * C_cut * J_L / ρ_T2) / α +
        (2 * C_cut * I_L / (ρ_T2 * L ^ 2)) / α := by
    dsimp only [M_L, osc_L, α] at hy1 hy2 ⊢
    linarith [htest, hlow_KD, hup_vel, hup_Ctrl, hup_C, hy1, hy2]
  have hdiv_α := mul_le_mul_of_nonneg_left hcombined (by positivity : 0 ≤ 2 / α)
  have hEL_le : E_L ≤ 3 * osc_L + (3 * C_cut / α) * I_L +
      (4 * C_cut / (α ^ 2 * ρ_T2)) * J_L + (4 * C_cut / (α ^ 2 * ρ_T2 * L ^ 2)) * I_L := by
    have hα_ne : α ≠ 0 := hα.ne'
    have h1 : (2 / α) * ((α / 2 : ℝ) * E_L) = E_L := by field_simp [hα_ne]
    have h2 : (2 / α) * ((3 * α / 2 : ℝ) * osc_L +
        (3 / 2 : ℝ) * C_cut * I_L +
        (2 * C_cut * J_L / ρ_T2) / α +
        (2 * C_cut * I_L / (ρ_T2 * L ^ 2)) / α) =
        3 * osc_L + (3 * C_cut / α) * I_L +
        (4 * C_cut / (α ^ 2 * ρ_T2)) * J_L + (4 * C_cut / (α ^ 2 * ρ_T2 * L ^ 2)) * I_L := by
      rw [mul_add, mul_add, mul_add]
      have ha : (2 / α) * ((3 * α / 2 : ℝ) * osc_L) = 3 * osc_L := by
        rw [show (2 / α) * ((3 * α / 2 : ℝ) * osc_L) = (α / α) * (3 * osc_L) by ring,
          div_self hα_ne, one_mul]
      have hb : (2 / α) * ((3 / 2 : ℝ) * C_cut * I_L) = (3 * C_cut / α) * I_L := by ring
      have hc : (2 / α) * ((2 * C_cut * J_L / ρ_T2) / α) = (4 * C_cut / (α ^ 2 * ρ_T2)) * J_L := by
        simp only [div_eq_mul_inv, mul_inv, ← inv_pow]; ring
      have hd : (2 / α) * ((2 * C_cut * I_L / (ρ_T2 * L ^ 2)) / α) =
          (4 * C_cut / (α ^ 2 * ρ_T2 * L ^ 2)) * I_L := by
        simp only [div_eq_mul_inv, mul_inv, ← inv_pow]; ring
      rw [ha, hb, hc, hd]
    linarith [hdiv_α, h1, h2]
  have hosc_bd : osc_L ≤ J_L / ρ_T2 + I_L :=
    mul_sqrt_mul_le_div_add hL_pos.le hρ_T2 hL_lt.le hJ_nn hI_nn
  have hα_pos : 0 < α := hα
  have hinv_le1 : 1 ≤ 1 / α := (one_le_div hα_pos).mpr hα_le1
  have hinv_le2 : 1 ≤ 1 / α ^ 2 := (one_le_div (sq_pos_of_pos hα_pos)).mpr
    (by rw [sq]; exact (mul_le_of_le_one_left hα_pos.le hα_le1).trans hα_le1)
  have hinv_1_le_2 : 1 / α ≤ 1 / α ^ 2 := by
    rw [div_le_div_iff₀ hα_pos (sq_pos_of_pos hα_pos)]
    simpa [one_mul, sq] using mul_le_mul_of_nonneg_left hα_le1 hα_pos.le
  have hmax1 : 1 ≤ max (1 : ℝ) (1 / (ρ_T2 * L ^ 2)) := le_max_left _ _
  have hmax2 : 1 / (ρ_T2 * L ^ 2) ≤ max (1 : ℝ) (1 / (ρ_T2 * L ^ 2)) := le_max_right _ _
  have hI_coef1 : 3 ≤ (3 / α ^ 2) * max (1 : ℝ) (1 / (ρ_T2 * L ^ 2)) := by
    calc
      (3 : ℝ) ≤ 3 * (1 / α ^ 2) := le_mul_of_one_le_right (by norm_num) hinv_le2
      _ = 3 / α ^ 2 := by ring
      _ ≤ (3 / α ^ 2) * max (1 : ℝ) (1 / (ρ_T2 * L ^ 2)) :=
        le_mul_of_one_le_right (by positivity) hmax1
  have hI_coef2 : 3 * C_cut / α ≤ (3 * C_cut / α ^ 2) * max (1 : ℝ) (1 / (ρ_T2 * L ^ 2)) := by
    calc
      3 * C_cut / α = (3 * C_cut) * (1 / α) := by ring
      _ ≤ (3 * C_cut) * (1 / α ^ 2) := mul_le_mul_of_nonneg_left hinv_1_le_2 (by positivity)
      _ = 3 * C_cut / α ^ 2 := by ring
      _ ≤ (3 * C_cut / α ^ 2) * max (1 : ℝ) (1 / (ρ_T2 * L ^ 2)) :=
        le_mul_of_one_le_right (by positivity) hmax1
  have hI_coef3 : 4 * C_cut / (α ^ 2 * ρ_T2 * L ^ 2) ≤
      (4 * C_cut / α ^ 2) * max (1 : ℝ) (1 / (ρ_T2 * L ^ 2)) := by
    have heq : 4 * C_cut / (α ^ 2 * ρ_T2 * L ^ 2) = (4 * C_cut / α ^ 2) * (1 / (ρ_T2 * L ^ 2)) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hmax2 (by positivity)
  have hJ_coef1 : 3 / ρ_T2 ≤ (3 / α ^ 2) * ρ_T2⁻¹ := by
    have h3 : (3 : ℝ) ≤ 3 / α ^ 2 := by
      calc
        (3 : ℝ) ≤ 3 * (1 / α ^ 2) := le_mul_of_one_le_right (by norm_num) hinv_le2
        _ = 3 / α ^ 2 := by ring
    calc
      3 / ρ_T2 = 3 * ρ_T2⁻¹ := by ring
      _ ≤ (3 / α ^ 2) * ρ_T2⁻¹ := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hJ_coef2 : 4 * C_cut / (α ^ 2 * ρ_T2) ≤ (7 * C_cut / α ^ 2) * ρ_T2⁻¹ := by
    have heq : 4 * C_cut / (α ^ 2 * ρ_T2) = (4 * C_cut / α ^ 2) * ρ_T2⁻¹ := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith [hC_cut]) (sq_nonneg α)) (by positivity)
  have hsum_I : (3 + 3 * C_cut / α + 4 * C_cut / (α ^ 2 * ρ_T2 * L ^ 2)) * I_L ≤
      ((3 + 7 * C_cut) / α ^ 2) * max 1 (1 / (ρ_T2 * L ^ 2)) * I_L := by
    have hsum_eq : (3 / α ^ 2) * max (1 : ℝ) (1 / (ρ_T2 * L ^ 2)) +
        (3 * C_cut / α ^ 2) * max (1 : ℝ) (1 / (ρ_T2 * L ^ 2)) +
        (4 * C_cut / α ^ 2) * max (1 : ℝ) (1 / (ρ_T2 * L ^ 2)) =
        ((3 + 7 * C_cut) / α ^ 2) * max (1 : ℝ) (1 / (ρ_T2 * L ^ 2)) := by ring
    have hc : 3 + 3 * C_cut / α + 4 * C_cut / (α ^ 2 * ρ_T2 * L ^ 2) ≤
        ((3 + 7 * C_cut) / α ^ 2) * max 1 (1 / (ρ_T2 * L ^ 2)) := by
      linarith [hI_coef1, hI_coef2, hI_coef3, hsum_eq]
    exact mul_le_mul_of_nonneg_right hc hI_nn
  have hsum_J : (3 / ρ_T2 + 4 * C_cut / (α ^ 2 * ρ_T2)) * J_L ≤
      ((3 + 7 * C_cut) / α ^ 2) * ρ_T2⁻¹ * J_L := by
    have hsum_eq : (3 / α ^ 2) * ρ_T2⁻¹ + (7 * C_cut / α ^ 2) * ρ_T2⁻¹ =
        ((3 + 7 * C_cut) / α ^ 2) * ρ_T2⁻¹ := by ring
    have hc : 3 / ρ_T2 + 4 * C_cut / (α ^ 2 * ρ_T2) ≤ ((3 + 7 * C_cut) / α ^ 2) * ρ_T2⁻¹ := by
      linarith [hJ_coef1, hJ_coef2, hsum_eq]
    exact mul_le_mul_of_nonneg_right hc hJ_nn
  have hexpand : 3 * (J_L / ρ_T2 + I_L) + (3 * C_cut / α) * I_L +
      (4 * C_cut / (α ^ 2 * ρ_T2)) * J_L + (4 * C_cut / (α ^ 2 * ρ_T2 * L ^ 2)) * I_L =
      (3 + 3 * C_cut / α + 4 * C_cut / (α ^ 2 * ρ_T2 * L ^ 2)) * I_L +
        (3 / ρ_T2 + 4 * C_cut / (α ^ 2 * ρ_T2)) * J_L := by ring
  have hrhs : ((3 + 7 * C_cut) / α ^ 2) * max 1 (1 / (ρ_T2 * L ^ 2)) * I_L +
      ((3 + 7 * C_cut) / α ^ 2) * ρ_T2⁻¹ * J_L =
      ((3 + 7 * C_cut) / (1 + K / ρ_T2) ^ 2) *
        (max 1 (1 / (ρ_T2 * L ^ 2)) * I_L + ρ_T2⁻¹ * J_L) := by
    dsimp only [α]; ring
  linarith [hEL_le, hosc_bd, hsum_I, hsum_J, hexpand, hrhs]

end Helpers

section BoundaryLSI

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- **Corollary 5.1** (`cor:boundary-lsi`, positive-curvature branch `\eqref{eq:positive-lsi}`). -/
theorem space_time_lsi_nonpositive_boundary_pos
    (T : ℝ) (hT : 0 < T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (K : ℝ) (hK : 0 < K)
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
    let μ_X_pm : ProbabilityMeasure V := ⟨μ_X, isProbabilityMeasure_gibbsMeasure hZ⟩
    (∃ W₀ : Z → V, Admissible W₀ ∧ Action W₀ < ⊤) →
    ∀ (T_opt : Icc 0 T → V → V)
      (_hT_meas : ∀ t : Icc 0 T, Measurable (T_opt t))
      (_hT_push : ∀ t : Icc 0 T, ((ν t).map Prod.fst : Measure V).map (T_opt t) = μ_X)
      (_hT_opt : ∀ t : Icc 0 T,
        (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure V)) =
          transportCost 2 ((ν t).map Prod.fst) μ_X_pm),
      (∫ z : P, ⟪z.2, z.1 - T_opt ⟨0, ⟨le_rfl, hT.le⟩⟩ z.1⟫ ∂(ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)) ≤
        (∫ z : P, ⟪z.2, z.1 - T_opt ⟨T, ⟨hT.le, le_rfl⟩⟩ z.1⟫ ∂(ν ⟨T, ⟨hT.le, le_rfl⟩⟩ : Measure P)) →
      klDiv (τ ⊗ₘ κ) (τ.prod μ) < ⊤ ∧
      A_T < ⊤ ∧
      (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal ≤ (1 / (2 * K)) * A_T.toReal + (3 / 2 : ℝ) * I_v_T := by
  intro μ_X μ τ hμ2 ν g hg0 hmass hν hinitial2 hinitialEntropy hFisher
    κ f w ρ Ω J_curr Admissible Action A_T I_v_T μ_X_pm hex T_opt hT_meas hT_push hT_opt hC_bd
  have hmain := space_time_hwi T hT U hU hZ K hHessian hμ2 ν g hg0 hmass hν
    hinitial2 hinitialEntropy hFisher hex
  obtain ⟨_hC_cont, hkl_lt, _hkl_avg, hAT_lt, _hWv_int, _hWx_int, hHWI⟩ :=
    hmain.2.2.2 T_opt hT_meas hT_push hT_opt
  let W_x_T_sq : ℝ :=
    (∫ t in Ioo 0 T, (transportCost 2 ((ν (projIcc 0 T hT.le t)).map Prod.fst) μ_X_pm).toReal) / T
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
  have hC_nonpos : ((∫ z : P, ⟪z.2, z.1 - T_opt ⟨0, ⟨le_rfl, hT.le⟩⟩ z.1⟫
      ∂(ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)) -
      (∫ z : P, ⟪z.2, z.1 - T_opt ⟨T, ⟨hT.le, le_rfl⟩⟩ z.1⟫
        ∂(ν ⟨T, ⟨hT.le, le_rfl⟩⟩ : Measure P))) / T ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hC_bd) hT.le
  have hWx_nn : 0 ≤ W_x_T_sq :=
    div_nonneg (integral_nonneg fun _ => ENNReal.toReal_nonneg) hT.le
  have hWv_nn : 0 ≤ W_v_T_sq :=
    div_nonneg (integral_nonneg fun _ =>
      integral_nonneg fun _ => mul_nonneg (integral_nonneg fun _ => ENNReal.toReal_nonneg) (sq_nonneg _)) hT.le
  have hIv_nn : 0 ≤ I_v_T := div_nonneg ENNReal.toReal_nonneg hT.le
  have hspatial := mul_sqrt_sub_half_mul_sq_le (w := Real.sqrt W_x_T_sq) (a := A_T.toReal) hK
    ENNReal.toReal_nonneg
  rw [Real.sq_sqrt hWx_nn] at hspatial
  have hvel := three_mul_sqrt_sub_three_halves_sq_le (w := Real.sqrt W_v_T_sq) hIv_nn
  rw [Real.sq_sqrt hWv_nn] at hvel
  refine ⟨hkl_lt, hAT_lt, ?_⟩
  change (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal ≤
    ((∫ z : P, ⟪z.2, z.1 - T_opt ⟨0, ⟨le_rfl, hT.le⟩⟩ z.1⟫
        ∂(ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)) -
      (∫ z : P, ⟪z.2, z.1 - T_opt ⟨T, ⟨hT.le, le_rfl⟩⟩ z.1⟫
        ∂(ν ⟨T, ⟨hT.le, le_rfl⟩⟩ : Measure P))) / T +
      Real.sqrt W_x_T_sq * Real.sqrt A_T.toReal +
      3 * Real.sqrt W_v_T_sq * Real.sqrt I_v_T -
      (K / 2 : ℝ) * W_x_T_sq - (3 / 2 : ℝ) * W_v_T_sq at hHWI
  have hdiv_eq : A_T.toReal / (2 * K) = (1 / (2 * K)) * A_T.toReal := by ring
  linarith [hHWI, hC_nonpos, hspatial, hvel, hdiv_eq]

/-- **Corollary 5.1** (`cor:boundary-lsi`, semiconvex branch `\eqref{eq:negative-lsi}`). -/
theorem space_time_lsi_nonpositive_boundary_semiconvex
    (T : ℝ) (hT : 0 < T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (K : ℝ) (hK : K ≤ 0)
    (hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v)
    (hμ2 : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) < ⊤)
    (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
    (hg0 : ∀ s, ∀ᵐ z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V)), 0 ≤ g s z)
    (hmass : ∀ s, (∫ z, g s z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1)
    (hν : ∀ s, (ν s : Measure P) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity (fun z => ENNReal.ofReal (g s z)))
    (hinitial2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂(ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)) < ⊤)
    (hinitialEntropy : klDiv (ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)) < ⊤)
    (hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
      (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))
      ∂volume.restrict (Ioo 0 T)) < ⊤) :
    let μ_X : Measure V := gibbsMeasure volume U hZ
    let μ : Measure P := μ_X.prod (stdGaussian V)
    let τ : Measure ℝ := (ENNReal.ofReal T)⁻¹ • volume.restrict (Ioo 0 T)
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
    let μ_X_pm : ProbabilityMeasure V := ⟨μ_X, isProbabilityMeasure_gibbsMeasure hZ⟩
    (∃ W₀ : Z → V, Admissible W₀ ∧ Action W₀ < ⊤) →
    ∀ (ρ_T2 : ℝ) (_hρ_T2 : 0 < ρ_T2)
      (_hT2 : ∀ σ : ProbabilityMeasure V,
        transportCost 2 σ μ_X_pm ≤ ENNReal.ofReal (2 / ρ_T2) * klDiv (σ : Measure V) μ_X)
      (_hα : 0 < 1 + K / ρ_T2),
    ∀ (T_opt : Icc 0 T → V → V)
      (_hT_meas : ∀ t : Icc 0 T, Measurable (T_opt t))
      (_hT_push : ∀ t : Icc 0 T, ((ν t).map Prod.fst : Measure V).map (T_opt t) = μ_X)
      (_hT_opt : ∀ t : Icc 0 T,
        (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure V)) =
          transportCost 2 ((ν t).map Prod.fst) μ_X_pm),
      (∫ z : P, ⟪z.2, z.1 - T_opt ⟨0, ⟨le_rfl, hT.le⟩⟩ z.1⟫ ∂(ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)) ≤
        (∫ z : P, ⟪z.2, z.1 - T_opt ⟨T, ⟨hT.le, le_rfl⟩⟩ z.1⟫ ∂(ν ⟨T, ⟨hT.le, le_rfl⟩⟩ : Measure P)) →
      klDiv (τ ⊗ₘ κ) (τ.prod μ) < ⊤ ∧
      A_T < ⊤ ∧
      (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal ≤
        (1 / 2 : ℝ) * I_v_T +
          (Real.sqrt A_T.toReal + Real.sqrt (A_T.toReal + 2 * (1 + K / ρ_T2) * ρ_T2 * I_v_T)) ^ 2 /
            (2 * (1 + K / ρ_T2) ^ 2 * ρ_T2) ∧
      (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal ≤
        (2 / ((1 + K / ρ_T2) ^ 2 * ρ_T2)) * A_T.toReal + (1 / 2 + 2 / (1 + K / ρ_T2)) * I_v_T := by
  intro μ_X μ τ κ f w ρ Ω J_curr Admissible Action A_T I_v_T μ_X_pm ⟨W₀, hW₀_adm, hW₀_act⟩
    ρ_T2 hρ_T2 hT2 hα T_opt hT_meas hT_push hT_opt hC_bd
  let α : ℝ := 1 + K / ρ_T2
  have hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(μ_X_pm : Measure V)) < ⊤ := by
    change (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂μ_X) < ⊤
    have hfst : μ_X = μ.fst := (Measure.fst_prod (μ := μ_X) (ν := stdGaussian V)).symm
    rw [hfst, Measure.fst, lintegral_map (by fun_prop) measurable_fst]
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hμ2
    rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
  have hσ_ent : klDiv (μ_X_pm : Measure V) μ_X ≠ ⊤ := by
    change klDiv μ_X μ_X ≠ ⊤; simp [klDiv_self]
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
  have hmain₀ := (hcomp₀.2.2 μ_X_pm hσ2 hσ_ent).2 T_opt hT_meas hT_push hT_opt
  have hkl_finite : ∀ s : Icc 0 T,
      klDiv (ν s : Measure P) μ ≠ ⊤ ∧ klDiv ((ν s).map Prod.fst : Measure V) μ_X ≠ ⊤ :=
    hmain₀.2.2.2.2.2.2.1
  have hvel := avg_velocity_entropy_hwi_and_lsi T hT U hU hZ ν g hg0 hmass hν hFisher hkl_finite
  have hac (s : Icc 0 T) : (ν s : Measure P) ≪ μ := by rw [hν]; exact withDensity_absolutelyContinuous _ _
  have hfinite_s (s : Icc 0 T) : klDiv (ν s : Measure P) μ < ⊤ := (hkl_finite s).1.lt_top
  have hspace_kl := narrow_curve_spacetime_klDiv_eq_average hT ν μ hac hfinite_s
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hmain₀.2.2.2.2.2.2.2.1.1)
  let H_tot_ext : ℝ → ℝ := fun t => (klDiv (ν (projIcc 0 T hT.le t) : Measure P) μ).toReal
  let H_x_ext : ℝ → ℝ := fun t => (klDiv ((ν (projIcc 0 T hT.le t)).map Prod.fst : Measure V) μ_X).toReal
  let H_v_ext : ℝ → ℝ := fun t => H_tot_ext t - H_x_ext t
  let Wx_sq_at : ℝ → ℝ := fun t =>
    (transportCost 2 ((ν (projIcc 0 T hT.le t)).map Prod.fst) μ_X_pm).toReal
  let W_x_T_sq : ℝ := (∫ t in Ioo 0 T, Wx_sq_at t) / T
  let H_x_avg : ℝ := (∫ t in Ioo 0 T, H_x_ext t) / T
  let H_v_avg : ℝ := (∫ t in Ioo 0 T, H_v_ext t) / T
  let C : Icc 0 T → ℝ := fun t => ∫ z : P, ⟪z.2, z.1 - T_opt t z.1⟫ ∂(ν t : Measure P)
  have hWx_int : IntegrableOn Wx_sq_at (Ioo 0 T) volume := by
    have h2 : Continuous (fun s : Icc 0 T => (transportCost 2 ((ν s).map Prod.fst) μ_X_pm).toReal) := by
      have heq : (fun s : Icc 0 T => (transportCost 2 ((ν s).map Prod.fst) μ_X_pm).toReal) =
          fun s : Icc 0 T => 2 * ((1 / 2 : ℝ) * (transportCost 2 ((ν s).map Prod.fst) μ_X_pm).toReal) := by
        funext s; ring
      rw [heq]; exact continuous_const.mul hmain₀.1
    exact (h2.comp continuous_projIcc).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hHx_int : IntegrableOn H_x_ext (Ioo 0 T) volume := hmain₀.2.2.2.2.2.2.2.1.2.1
  have hHv_int : IntegrableOn H_v_ext (Ioo 0 T) volume := hmain₀.2.2.2.2.2.2.2.1.2.2.1
  have hHtot_int : IntegrableOn H_tot_ext (Ioo 0 T) volume := hmain₀.2.2.2.2.2.2.2.1.1
  have htot_eq_sum : (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal = H_x_avg + H_v_avg := by
    have htot_avg : (∫ t in Ioo 0 T, H_tot_ext t) / T = (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal := by
      rw [hspace_kl.2, intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    have hsum : (∫ t in Ioo 0 T, H_tot_ext t) =
        (∫ t in Ioo 0 T, H_x_ext t) + ∫ t in Ioo 0 T, H_v_ext t := by
      rw [← integral_add hHx_int hHv_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      dsimp only [H_v_ext]; ring
    rw [← htot_avg, hsum, add_div]
  have hfor_all_W : ∀ W : Z → V, Admissible W → Action W < ⊤ →
      H_x_avg + (K / 2 : ℝ) * W_x_T_sq ≤
        2 * H_v_avg + Real.sqrt W_x_T_sq * Real.sqrt (Action W).toReal := by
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
    have hmainW := (hcompW.2.2 μ_X_pm hσ2 hσ_ent).2 T_opt hT_meas hT_push hT_opt
    let D_ext : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Wx_sq_at t
    let C_ext : ℝ → ℝ := fun t => C (projIcc 0 T hT.le t)
    let Ctrl_ext : ℝ → ℝ := fun t =>
      ∫ z : P, ⟪W (t, z), z.1 - T_opt (projIcc 0 T hT.le t) z.1⟫ ∂μ
    let f_int : ℝ → ℝ := fun t =>
      (3 * H_v_ext t + Ctrl_ext t) - (H_tot_ext t + K * D_ext t)
    have hf_int : IntegrableOn f_int (Ioo 0 T) volume := by
      have hi_ctrl : IntegrableOn Ctrl_ext (Ioo 0 T) volume := hmainW.2.2.2.2.2.2.2.1.2.2.2
      exact ((hHv_int.const_mul 3).add hi_ctrl).sub (hHtot_int.add ((hWx_int.const_mul (1 / 2)).const_mul K))
    have hC_cont_on : ContinuousOn C_ext (Icc 0 T) :=
      (hmainW.2.1.comp continuous_projIcc).continuousOn
    have hdist_f : ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
        (∀ t, 0 ≤ η t) → -(∫ t in Ioo 0 T, C_ext t * deriv η t) ≤ ∫ t in Ioo 0 T, f_int t * η t := by
      intro η hη2 hη_hc hη_ts hη_nn
      have hd := (hmainW.2.2.2.2.2.2.2.2.2 η hη2 hη_hc hη_ts hη_nn).2
      have hkl0 : (klDiv (μ_X_pm : Measure V) μ_X).toReal = 0 := by
        change (klDiv μ_X μ_X).toReal = 0; simp [klDiv_self]
      change (-∫ t in Ioo 0 T, C_ext t * deriv η t) +
          ∫ t in Ioo 0 T, (H_tot_ext t - (klDiv (μ_X_pm : Measure V) μ_X).toReal + K * D_ext t) * η t ≤
        ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t at hd
      rw [hkl0] at hd
      simp only [sub_zero] at hd
      obtain ⟨M, hM⟩ := hη_hc.isCompact.bddAbove_image hη2.continuous.abs.continuousOn
      have hM_nn : 0 ≤ max M 0 := le_max_right _ _
      have hi_1 : IntegrableOn (fun t => (H_tot_ext t + K * D_ext t) * η t) (Ioo 0 T) volume := by
        refine (hHtot_int.add ((hWx_int.const_mul (1 / 2)).const_mul K)).norm.const_mul (max M 0) |>.mono' ?_ ?_
        · exact (hHtot_int.add ((hWx_int.const_mul (1 / 2)).const_mul K)).aestronglyMeasurable.mul
            hη2.continuous.measurable.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
          rw [norm_mul]
          have hη_bd : ‖η t‖ ≤ max M 0 := by
            by_cases htm : t ∈ tsupport η
            · exact (hM ⟨t, htm, rfl⟩).trans (le_max_left _ _)
            · rw [image_eq_zero_of_notMem_tsupport htm, norm_zero]; exact hM_nn
          exact (mul_le_mul_of_nonneg_left hη_bd (norm_nonneg _)).trans_eq (mul_comm _ _)
      have hi_2 : IntegrableOn (fun t => (3 * H_v_ext t + Ctrl_ext t) * η t) (Ioo 0 T) volume := by
        have hi_ctrl : IntegrableOn Ctrl_ext (Ioo 0 T) volume := hmainW.2.2.2.2.2.2.2.1.2.2.2
        refine ((hHv_int.const_mul 3).add hi_ctrl).norm.const_mul (max M 0) |>.mono' ?_ ?_
        · exact ((hHv_int.const_mul 3).add hi_ctrl).aestronglyMeasurable.mul
            hη2.continuous.measurable.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
          rw [norm_mul]
          have hη_bd : ‖η t‖ ≤ max M 0 := by
            by_cases htm : t ∈ tsupport η
            · exact (hM ⟨t, htm, rfl⟩).trans (le_max_left _ _)
            · rw [image_eq_zero_of_notMem_tsupport htm, norm_zero]; exact hM_nn
          exact (mul_le_mul_of_nonneg_left hη_bd (norm_nonneg _)).trans_eq (mul_comm _ _)
      have heq_sub : (fun t => f_int t * η t) =
          fun t => (3 * H_v_ext t + Ctrl_ext t) * η t - (H_tot_ext t + K * D_ext t) * η t := by
        funext t; dsimp only [f_int]; ring
      rw [heq_sub, integral_sub hi_2 hi_1]
      linarith
    have hint_diff := integrated_comparison_of_distributional hT hC_cont_on hf_int hdist_f
    have hCT_C0 : 0 ≤ C_ext T - C_ext 0 := by
      dsimp only [C_ext]
      rw [projIcc_of_mem hT.le ⟨hT.le, le_rfl⟩, projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩]
      exact sub_nonneg.mpr hC_bd
    have hint_nonneg : 0 ≤ ∫ t in Ioo 0 T, f_int t := hCT_C0.trans hint_diff
    have hf_int_eq : (∫ t in Ioo 0 T, f_int t) =
        2 * (∫ t in Ioo 0 T, H_v_ext t) + (∫ t in Ioo 0 T, Ctrl_ext t) -
          (∫ t in Ioo 0 T, H_x_ext t) - (K / 2 : ℝ) * (∫ t in Ioo 0 T, Wx_sq_at t) := by
      have hi_ctrl : IntegrableOn Ctrl_ext (Ioo 0 T) volume := hmainW.2.2.2.2.2.2.2.1.2.2.2
      have hi_KD : IntegrableOn (fun t => K * D_ext t) (Ioo 0 T) volume :=
        (hWx_int.const_mul (1 / 2)).const_mul K
      have hi_lhs : IntegrableOn (fun t => 3 * H_v_ext t + Ctrl_ext t) (Ioo 0 T) volume :=
        (hHv_int.const_mul 3).add hi_ctrl
      have hi_rhs : IntegrableOn (fun t => H_tot_ext t + K * D_ext t) (Ioo 0 T) volume :=
        hHtot_int.add hi_KD
      change (∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) - (H_tot_ext t + K * D_ext t)) = _
      have htot_split : (∫ t in Ioo 0 T, H_tot_ext t) =
          (∫ t in Ioo 0 T, H_x_ext t) + ∫ t in Ioo 0 T, H_v_ext t := by
        rw [← integral_add hHx_int hHv_int]
        exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by dsimp only [H_v_ext]; ring
      have hD_eq : (∫ t in Ioo 0 T, D_ext t) = (1 / 2 : ℝ) * ∫ t in Ioo 0 T, Wx_sq_at t :=
        integral_const_mul (1 / 2 : ℝ) _
      rw [integral_sub hi_lhs hi_rhs, integral_add (hHv_int.const_mul 3) hi_ctrl,
        integral_add hHtot_int hi_KD, integral_const_mul, integral_const_mul, htot_split, hD_eq]
      ring
    rw [hf_int_eq] at hint_nonneg
    have hdiv := div_nonneg hint_nonneg hT.le
    rw [sub_div, sub_div, add_div, mul_div_assoc, mul_div_assoc] at hdiv
    have hCtrl_bd := abs_ctrl_le_sqrt_transportCost_mul_action T hT U hZ ν g hg0 hmass hν
      hcompW.1.1 W hW_adm.1 hW_ctrl μ_X_pm hσ2 T_opt hT_meas hT_push hT_opt hmainW.1
      hmainW.2.2.2.2.2.2.2.1.2.2.2
    have hAct_eq : (∫ t in Ioo 0 T, (∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ).toReal) / T = (Action W).toReal := by
      rw [hCtrl_bd.2.2.2.1]
      dsimp only [Action]
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hT.le, inv_mul_eq_div]
    have hCtrl_avg : (∫ t in Ioo 0 T, Ctrl_ext t) / T ≤
        Real.sqrt W_x_T_sq * Real.sqrt (Action W).toReal := by
      have h1 := hCtrl_bd.2.2.2.2.2
      dsimp only at h1
      change (∫ t in Ioo 0 T, Ctrl_ext t) / T ≤ Real.sqrt W_x_T_sq * Real.sqrt _ at h1
      rwa [hAct_eq] at h1
    change 0 ≤ 2 * H_v_avg + (∫ t in Ioo 0 T, Ctrl_ext t) / T - H_x_avg - (K / 2 : ℝ) * W_x_T_sq at hdiv
    linarith [hdiv, hCtrl_avg]
  have hinf := le_of_forall_admissible_control_le (P_adm := Admissible) (J := Action)
    (F := fun a : ℝ => 2 * H_v_avg + Real.sqrt W_x_T_sq * Real.sqrt a)
    ⟨W₀, hW₀_adm, hW₀_act⟩
    (fun a _ b _ hab => by
      have hsq : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
      nlinarith [Real.sqrt_nonneg W_x_T_sq])
    (by fun_prop)
    hfor_all_W
  have hT2_avg : W_x_T_sq ≤ (2 / ρ_T2) * H_x_avg := by
    have hpt : ∀ t ∈ Ioo 0 T, Wx_sq_at t ≤ (2 / ρ_T2) * H_x_ext t := fun t _ => by
      let ts := projIcc 0 T hT.le t
      have ht2 := hT2 ((ν ts).map Prod.fst)
      have hfin : ENNReal.ofReal (2 / ρ_T2) * klDiv ((ν ts).map Prod.fst : Measure V) μ_X ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hkl_finite ts).2
      have htr := ENNReal.toReal_mono hfin ht2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
      exact htr
    have hint : (∫ t in Ioo 0 T, Wx_sq_at t) ≤ (2 / ρ_T2) * ∫ t in Ioo 0 T, H_x_ext t := by
      rw [← integral_const_mul]
      exact integral_mono_ae hWx_int (hHx_int.const_mul (2 / ρ_T2))
        (ae_restrict_of_forall_mem measurableSet_Ioo hpt)
    have hdiv := div_le_div_of_nonneg_right hint hT.le
    simpa only [mul_div_assoc] using hdiv
  have hHx_nn : 0 ≤ H_x_avg :=
    div_nonneg (integral_nonneg fun _ => ENNReal.toReal_nonneg) hT.le
  have hIv_nn : 0 ≤ I_v_T := div_nonneg ENNReal.toReal_nonneg hT.le
  have hHv_lsi : H_v_avg ≤ (1 / 2 : ℝ) * I_v_T := by
    have h1 := hvel.2.2.2.2.2.2.1
    have hI_rw : (∫ t in Ioo 0 T, (velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
        (hg0 _) (hmass _)).toReal) / T = I_v_T := by
      rw [hvel.2.2.2.2.1]
    rw [hI_rw] at h1
    exact h1
  have hlhs_ge : α * H_x_avg ≤ H_x_avg + (K / 2 : ℝ) * W_x_T_sq := by
    have hmul : (K / 2 : ℝ) * ((2 / ρ_T2) * H_x_avg) ≤ (K / 2 : ℝ) * W_x_T_sq :=
      mul_le_mul_of_nonpos_left hT2_avg (by linarith)
    have heq : α * H_x_avg = H_x_avg + (K / 2 : ℝ) * ((2 / ρ_T2) * H_x_avg) := by
      dsimp only [α]; field_simp [hρ_T2.ne']
    linarith [heq, hmul]
  have hrhs_le : 2 * H_v_avg + Real.sqrt W_x_T_sq * Real.sqrt A_T.toReal ≤
      I_v_T + Real.sqrt (2 * A_T.toReal * H_x_avg / ρ_T2) := by
    have hsq1 : Real.sqrt W_x_T_sq ≤ Real.sqrt ((2 / ρ_T2) * H_x_avg) := Real.sqrt_le_sqrt hT2_avg
    have hsq2 : Real.sqrt W_x_T_sq * Real.sqrt A_T.toReal ≤
        Real.sqrt (2 * A_T.toReal * H_x_avg / ρ_T2) := by
      calc
        Real.sqrt W_x_T_sq * Real.sqrt A_T.toReal
            ≤ Real.sqrt ((2 / ρ_T2) * H_x_avg) * Real.sqrt A_T.toReal :=
          mul_le_mul_of_nonneg_right hsq1 (Real.sqrt_nonneg _)
        _ = Real.sqrt (((2 / ρ_T2) * H_x_avg) * A_T.toReal) :=
          (Real.sqrt_mul (by positivity) A_T.toReal).symm
        _ = Real.sqrt (2 * A_T.toReal * H_x_avg / ρ_T2) := by
          congr 1; ring
    linarith [hHv_lsi, hsq2]
  have hquad : α * H_x_avg ≤ I_v_T + Real.sqrt (2 * A_T.toReal * H_x_avg / ρ_T2) :=
    hlhs_ge.trans (hinf.2.trans hrhs_le)
  have hHx_q := le_quadratic_bound_of_le_sqrt hα hρ_T2 hHx_nn ENNReal.toReal_nonneg hquad
  have hHx_lin := hHx_q.trans (quadratic_bound_le_linear hα hρ_T2 ENNReal.toReal_nonneg hIv_nn)
  refine ⟨hspace_kl.1, hinf.1, ?_, ?_⟩
  · linarith [htot_eq_sum, hHx_q, hHv_lsi]
  · have hsum_lin : (1 / 2 : ℝ) * I_v_T + (2 * A_T.toReal / (α ^ 2 * ρ_T2) + 2 * I_v_T / α) =
        (2 / (α ^ 2 * ρ_T2)) * A_T.toReal + (1 / 2 + 2 / α) * I_v_T := by ring
    linarith [htot_eq_sum, hHx_lin, hHv_lsi, hsum_lin]

/-- **Corollary 5.1** (`cor:boundary-lsi`): Space-time LSI with a nonpositive
boundary term `C_{μ_X}(g_0) ≤ C_{μ_X}(g_T)`, covering both `K > 0`
(`\eqref{eq:positive-lsi}`) and `K ≤ 0` under Talagrand `T_2(ρ)`
(`\eqref{eq:negative-lsi}`). -/
theorem space_time_lsi_nonpositive_boundary
    (T : ℝ) (hT : 0 < T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (K : ℝ)
    (hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v)
    (hμ2 : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) < ⊤)
    (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
    (hg0 : ∀ s, ∀ᵐ z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V)), 0 ≤ g s z)
    (hmass : ∀ s, (∫ z, g s z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1)
    (hν : ∀ s, (ν s : Measure P) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity (fun z => ENNReal.ofReal (g s z)))
    (hinitial2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂(ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)) < ⊤)
    (hinitialEntropy : klDiv (ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)) < ⊤)
    (hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
      (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))
      ∂volume.restrict (Ioo 0 T)) < ⊤) :
    let μ_X : Measure V := gibbsMeasure volume U hZ
    let μ : Measure P := μ_X.prod (stdGaussian V)
    let τ : Measure ℝ := (ENNReal.ofReal T)⁻¹ • volume.restrict (Ioo 0 T)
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
    let μ_X_pm : ProbabilityMeasure V := ⟨μ_X, isProbabilityMeasure_gibbsMeasure hZ⟩
    (∃ W₀ : Z → V, Admissible W₀ ∧ Action W₀ < ⊤) →
    ∀ (T_opt : Icc 0 T → V → V)
      (_hT_meas : ∀ t : Icc 0 T, Measurable (T_opt t))
      (_hT_push : ∀ t : Icc 0 T, ((ν t).map Prod.fst : Measure V).map (T_opt t) = μ_X)
      (_hT_opt : ∀ t : Icc 0 T,
        (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure V)) =
          transportCost 2 ((ν t).map Prod.fst) μ_X_pm),
      (∫ z : P, ⟪z.2, z.1 - T_opt ⟨0, ⟨le_rfl, hT.le⟩⟩ z.1⟫ ∂(ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)) ≤
        (∫ z : P, ⟪z.2, z.1 - T_opt ⟨T, ⟨hT.le, le_rfl⟩⟩ z.1⟫ ∂(ν ⟨T, ⟨hT.le, le_rfl⟩⟩ : Measure P)) →
      klDiv (τ ⊗ₘ κ) (τ.prod μ) < ⊤ ∧
      A_T < ⊤ ∧
      (0 < K → (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal ≤ (1 / (2 * K)) * A_T.toReal + (3 / 2 : ℝ) * I_v_T) ∧
      (K ≤ 0 → ∀ (ρ_T2 : ℝ) (_hρ_T2 : 0 < ρ_T2)
        (_hT2 : ∀ σ : ProbabilityMeasure V,
          transportCost 2 σ μ_X_pm ≤ ENNReal.ofReal (2 / ρ_T2) * klDiv (σ : Measure V) μ_X)
        (_hα : 0 < 1 + K / ρ_T2),
        (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal ≤
          (1 / 2 : ℝ) * I_v_T +
            (Real.sqrt A_T.toReal + Real.sqrt (A_T.toReal + 2 * (1 + K / ρ_T2) * ρ_T2 * I_v_T)) ^ 2 /
              (2 * (1 + K / ρ_T2) ^ 2 * ρ_T2) ∧
        (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal ≤
          (2 / ((1 + K / ρ_T2) ^ 2 * ρ_T2)) * A_T.toReal + (1 / 2 + 2 / (1 + K / ρ_T2)) * I_v_T) := by
  intro μ_X μ τ κ f w ρ Ω J_curr Admissible Action A_T I_v_T μ_X_pm hex T_opt hT_meas hT_push hT_opt hC_bd
  have hmain := space_time_hwi T hT U hU hZ K hHessian hμ2 ν g hg0 hmass hν
    hinitial2 hinitialEntropy hFisher hex
  obtain ⟨_hC_cont, hkl_lt, _hkl_avg, hAT_lt, _hWv_int, _hWx_int, _hHWI⟩ :=
    hmain.2.2.2 T_opt hT_meas hT_push hT_opt
  refine ⟨hkl_lt, hAT_lt, ?_, ?_⟩
  · intro hK_pos
    exact (space_time_lsi_nonpositive_boundary_pos T hT U hU hZ K hK_pos hHessian
      hμ2 ν g hg0 hmass hν hinitial2 hinitialEntropy hFisher hex T_opt hT_meas hT_push hT_opt hC_bd).2.2
  · intro hK_nonpos ρ_T2 hρ_T2 hT2 hα
    exact (space_time_lsi_nonpositive_boundary_semiconvex T hT U hU hZ K hK_nonpos hHessian
      hμ2 ν g hg0 hmass hν hinitial2 hinitialEntropy hFisher hex ρ_T2 hρ_T2 hT2 hα
      T_opt hT_meas hT_push hT_opt hC_bd).2.2

end BoundaryLSI

section SubintervalEstimates

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P
local notation "Phase" => WithLp 2 (V × V)

/-- Pointwise a.e. bound `|C_σ(g_t)| ≤ W_2(q_t μ_X, σ) √I_v(g_t)` (`\eqref{eq:current-size}`). -/
theorem ae_abs_current_le_sqrt_transportCost_mul_fisher
    (T : ℝ) (hT : 0 < T) (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
    (hg0 : ∀ s, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g s z)
    (hmass : ∀ s, (∫ z, g s z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    (hν : ∀ s, (ν s : Measure P) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity (fun z => ENNReal.ofReal (g s z)))
    (hmom2 : ∀ s : Icc 0 T,
      (∫⁻ z : Phase, ‖z‖ₑ ^ (2 : ℝ) ∂((ν s).map (WithLp.toLp 2) : Measure Phase)) < ⊤)
    (hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
      (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))
      ∂volume.restrict (Ioo 0 T)) < ⊤)
    (σ : ProbabilityMeasure V)
    (hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(σ : Measure V)) < ⊤)
    (T_opt : Icc 0 T → V → V)
    (hT_meas : ∀ s : Icc 0 T, Measurable (T_opt s))
    (hT_push : ∀ s : Icc 0 T, ((ν s).map Prod.fst : Measure V).map (T_opt s) = (σ : Measure V))
    (hT_opt : ∀ s : Icc 0 T,
      (∫⁻ x : V, edist x (T_opt s x) ^ (2 : ℝ) ∂((ν s).map Prod.fst : Measure V)) =
        transportCost 2 ((ν s).map Prod.fst) σ) :
    let _μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let C_ext : ℝ → ℝ := fun t =>
      ∫ z : P, ⟪z.2, z.1 - T_opt (projIcc 0 T hT.le t) z.1⟫ ∂(ν (projIcc 0 T hT.le t) : Measure P)
    let Wx_sq_at : ℝ → ℝ := fun t =>
      (transportCost 2 ((ν (projIcc 0 T hT.le t)).map Prod.fst) σ).toReal
    let I_at : ℝ → ℝ := fun t =>
      (velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
        (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))).toReal
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      |C_ext t| ≤ Real.sqrt (Wx_sq_at t) * Real.sqrt (I_at t) := by
  intro _μ C_ext Wx_sq_at I_at
  let μ_X := gibbsMeasure volume U hZ
  let κ_v := stdGaussian V
  let μ := μ_X.prod κ_v
  let τ := (volume : Measure ℝ).restrict (Ioo 0 T)
  have _ : IsFiniteMeasure τ := ⟨by simp⟩
  let κ_curv := probabilityCurveKernel hT.le ν
  let f : Z → ℝ := fun p => (κ_curv.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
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
  obtain ⟨H_grad, _hH_sm, hH_mem, hweak_G, _hG_act⟩ :=
    narrow_curve_fisher_joint_gradient hT.le τ U hU hZ ν g hg0 hmass hν hFisher
  have hback : (volume : Measure P) ≪ μ := by
    dsimp only [μ]
    rw [gibbs_prod_stdGaussian_eq_withDensity U hZ]
    exact withDensity_absolutelyContinuous'
      (contDiff_gibbs_phase_density U hU).continuous.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (gibbs_phase_density_pos U hZ z)).ne')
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
      Integrable (fun x : V => ‖x - T_opt s x‖ ^ 2) ((ν s).map Prod.fst : Measure V) ∧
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
    refine ⟨hdisp_int, ?_⟩
    rw [← heq_cost, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  filter_upwards [hF_lt_ae, hweak_G, hG_slice_mem, hG_sq_int.prod_right_ae] with
    t _hFt hwg_t hH_mem_t hH_sq_t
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
  have hν_eq_f : (ν ts : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (f (t, z))) :=
    ((hd.2.2.1 t).2.2).symm
  have hdisp_P : Integrable (fun z : P => ‖z.1 - T_opt ts z.1‖ ^ 2) (ν ts : Measure P) ∧
      (∫ z : P, ‖z.1 - T_opt ts z.1‖ ^ 2 ∂(ν ts : Measure P)) = Wx_sq_at t := by
    have hmap_int : Integrable (fun z : P => ‖z.1 - T_opt ts z.1‖ ^ 2) (ν ts : Measure P) := by
      have h1 := (hdisp_cost ts).1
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
  have hf_disp_int : Integrable (fun z : P => f (t, z) * ‖z.1 - T_opt ts z.1‖ ^ 2) μ := by
    have h1 := hdisp_P.1
    rw [hν_eq_f, integrable_withDensity_iff_integrable_smul₀'
      hf_mt.ennreal_ofReal.aemeasurable (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)] at h1
    exact h1.congr (Eventually.of_forall fun z => by
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hf0_t z)])
  have hf_disp_val : (∫ z : P, f (t, z) * ‖z.1 - T_opt ts z.1‖ ^ 2 ∂μ) = Wx_sq_at t := by
    have h1 := hdisp_P.2
    rw [hν_eq_f, integral_withDensity_eq_integral_toReal_smul₀
      hf_mt.ennreal_ofReal.aemeasurable (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hf0_t z)]
  have hξ_int : Integrable (fun x : V => (∫ v : V, f (t, (x, v)) ∂κ_v) * ‖x - T_opt ts x‖ ^ 2) μ_X := by
    have h_left : Integrable (fun x : V => ∫ v : V, f (t, (x, v)) * ‖x - T_opt ts x‖ ^ 2 ∂κ_v) μ_X :=
      hf_disp_int.integral_prod_left
    exact h_left.congr (Eventually.of_forall fun x => integral_mul_const _ _)
  obtain ⟨hi_lhs, _hi_rhs, heq_pair⟩ :=
    integral_velocity_score_inner_spatial_eq hZ hf_mt hf0_t hf_mass_t hwg_f hH_mem_t
      (measurable_id.sub (hT_meas ts)).aemeasurable hξ_int
  have hC_eq_rhs : C_ext t = ∫ p : P, f (t, p) * ⟪p.2, p.1 - T_opt ts p.1⟫ ∂μ := by
    dsimp only [C_ext]
    rw [hν_eq_f, integral_withDensity_eq_integral_toReal_smul₀
      hf_mt.ennreal_ofReal.aemeasurable (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hf0_t p)]
  let a : P → ℝ := fun p => 2 * ‖H_grad (t, p)‖
  let b : P → ℝ := fun p => Real.sqrt (f (t, p)) * ‖p.1 - T_opt ts p.1‖
  have ha0 (p : P) : 0 ≤ a p := by dsimp only [a]; positivity
  have hb0 (p : P) : 0 ≤ b p := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have ha_sm : AEStronglyMeasurable a μ := (hH_mem_t.aestronglyMeasurable.norm.const_mul 2)
  have hb_m : Measurable b :=
    hf_mt.sqrt.mul ((measurable_fst.sub ((hT_meas ts).comp measurable_fst)).norm)
  have ha2_int : Integrable (fun p : P => a p ^ 2) μ := by
    have heq : (fun p : P => a p ^ 2) = fun p : P => 4 * ‖H_grad (t, p)‖ ^ 2 := by
      funext p; dsimp only [a]; ring
    rw [heq]; exact hH_sq_t.const_mul 4
  have hb2_int : Integrable (fun p : P => b p ^ 2) μ := by
    refine hf_disp_int.congr (Eventually.of_forall fun p => ?_)
    dsimp only [b]; rw [mul_pow, Real.sq_sqrt (hf0_t p)]
  obtain ⟨_hab_int, hab_cs⟩ := integral_mul_le_sqrt_mul_sqrt_gen ha0 hb0 ha_sm
    hb_m.aestronglyMeasurable ha2_int hb2_int
  have ha2_val : (∫ p : P, a p ^ 2 ∂μ) = I_at t := by
    have heq : (fun p : P => a p ^ 2) = fun p : P => 4 * ‖H_grad (t, p)‖ ^ 2 := by
      funext p; dsimp only [a]; ring
    rw [heq, integral_const_mul, hI_eq_t]
  have hb2_val : (∫ p : P, b p ^ 2 ∂μ) = Wx_sq_at t := by
    rw [← hf_disp_val]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only [b]; rw [mul_pow, Real.sq_sqrt (hf0_t p)]
  rw [ha2_val, hb2_val] at hab_cs
  have hpt_in : ∀ p : P, |⟪(2 * Real.sqrt (f (t, p))) • H_grad (t, p), p.1 - T_opt ts p.1⟫| ≤
      a p * b p := fun p => by
    calc
      |⟪(2 * Real.sqrt (f (t, p))) • H_grad (t, p), p.1 - T_opt ts p.1⟫|
          ≤ ‖(2 * Real.sqrt (f (t, p))) • H_grad (t, p)‖ * ‖p.1 - T_opt ts p.1‖ :=
        abs_real_inner_le_norm _ _
      _ = ((2 * Real.sqrt (f (t, p))) * ‖H_grad (t, p)‖) * ‖p.1 - T_opt ts p.1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ = a p * b p := by dsimp only [a, b]; ring
  change (∫ p : P, ⟪(2 * Real.sqrt (f (t, p))) • H_grad (t, p), p.1 - T_opt ts p.1⟫ ∂μ) =
    ∫ p : P, f (t, p) * ⟪p.2, p.1 - T_opt ts p.1⟫ ∂μ at heq_pair
  calc
    |C_ext t| = |∫ p : P, ⟪(2 * Real.sqrt (f (t, p))) • H_grad (t, p), p.1 - T_opt ts p.1⟫ ∂μ| := by
      rw [hC_eq_rhs, ← heq_pair]
    _ ≤ ∫ p : P, |⟪(2 * Real.sqrt (f (t, p))) • H_grad (t, p), p.1 - T_opt ts p.1⟫| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ)
        fun p : P => ⟪(2 * Real.sqrt (f (t, p))) • H_grad (t, p), p.1 - T_opt ts p.1⟫
    _ ≤ ∫ p : P, a p * b p ∂μ :=
      integral_mono hi_lhs.abs _hab_int hpt_in
    _ ≤ Real.sqrt (Wx_sq_at t) * Real.sqrt (I_at t) := by
      rw [mul_comm] at hab_cs; exact hab_cs

/-- Subinterval entropy oscillation (`\eqref{eq:entropy-oscillation}`) on any closed `[a, b] ⊆ [0, T]`
with `a < b`. Uses the restriction of `gibbs_source_normalized_entropy_chain` to `Ioo a b`. -/
theorem subinterval_entropy_oscillation
    {T : ℝ} (hT : 0 < T) (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
    (hg0 : ∀ t, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g t z)
    (hmass : ∀ t, (∫ z, g t z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    (hlaw : ∀ t, (ν t : Measure P) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
        (fun z => ENNReal.ofReal (g t z)))
    (hinit : klDiv (ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)) < ⊤)
    (W : Z → V) (hW : Measurable W)
    (hcontrol : (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc 0 T hT.le t) z)
      ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)
      ∂volume.restrict (Ioo 0 T)) < ⊤)
    (hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
      (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))
      ∂volume.restrict (Ioo 0 T)) < ⊤) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let κ := probabilityCurveKernel hT.le ν
    let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : Z → ℝ := fun p => w p.2 * f p
    let B : Z → V := fun p => w p.2 • W p
    let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    let H : ℝ → ℝ := fun t => (klDiv (ν (projIcc 0 T hT.le t) : Measure P) μ).toReal
    let J_at : ℝ → ℝ := fun t =>
      (∫⁻ z : P, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ).toReal
    let I_at : ℝ → ℝ := fun t =>
      (velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
        (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))).toReal
    HasWeakDivergenceZero Ω volume
      (fun p => (ρ p, (ρ p • p.2.2, -(ρ p • gradient U p.2.1) + B p))) →
    ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ T →
      let L := b - a
      let E_L := (∫ u in Ioo a b, H u) / L
      let J_L := (∫ u in Ioo a b, J_at u) / L
      let I_L := (∫ u in Ioo a b, I_at u) / L
      ∀ t ∈ Icc a b, |H t - E_L| ≤ L * Real.sqrt (J_L * I_L) := by
  intro μ κ f w ρ B Ω H J_at I_at hPDE a b ha hab hb L E_L J_L I_L t ht
  let τ₀ := (volume : Measure ℝ).restrict (Ioo 0 T)
  let τ_ab := (volume : Measure ℝ).restrict (Ioo a b)
  have hsub : Ioo a b ⊆ Ioo 0 T := Ioo_subset_Ioo ha hb
  have hτ_le : τ_ab ≤ τ₀ := Measure.restrict_mono hsub le_rfl
  have hτ_ac : τ_ab ≪ τ₀ :=
    Measure.AbsolutelyContinuous.mk fun s _ hs => le_antisymm ((hτ_le s).trans hs.le) bot_le
  have hprod_le : τ_ab.prod (volume : Measure P) ≤ τ₀.prod (volume : Measure P) :=
    Measure.prod_mono hτ_le le_rfl
  have hcontrol_ab : (∫⁻ u, ∫⁻ z, (‖W (u, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc 0 T hT.le u) z) ∂μ ∂τ_ab) < ⊤ :=
    (lintegral_mono' hτ_le le_rfl).trans_lt hcontrol
  have hFisher_ab : (∫⁻ u, velocityFisherInformation U hZ (g (projIcc 0 T hT.le u))
      (hg0 (projIcc 0 T hT.le u)) (hmass (projIcc 0 T hT.le u)) ∂τ_ab) < ⊤ :=
    (lintegral_mono' hτ_le le_rfl).trans_lt hFisher
  obtain ⟨S, hS, hBn, hSn, hweak, hJ, _, _hfinite, hAC, hchain⟩ :=
    gibbs_source_normalized_entropy_chain hT.le U hU hZ hK ν g hg0 hmass hlaw
      hinit W hW hcontrol hFisher hPDE
  have hBn_ab : MemLp (fun p => (Real.sqrt (ρ p))⁻¹ • B p) 2 (τ_ab.prod volume) :=
    hBn.mono_measure hprod_le
  have hSn_ab : MemLp (fun p => (Real.sqrt (ρ p))⁻¹ • S p) 2 (τ_ab.prod volume) :=
    hSn.mono_measure hprod_le
  have hJ_ab : Integrable (fun p : Z => inner ℝ ((Real.sqrt (ρ p))⁻¹ • B p)
      ((Real.sqrt (ρ p))⁻¹ • S p)) (τ_ab.prod volume) :=
    hJ.mono_measure hprod_le
  have hd_ab := narrow_gibbs_curve_joint_lebesgue_density hT.le τ_ab U hU hZ ν g hg0 hmass hlaw
  have hcurrent_ab := narrow_gibbs_curve_ordinary_current_of_source hT.le τ_ab U hU hZ ν g
    hg0 hmass hlaw W hW hcontrol_ab
  obtain ⟨S₀, hS₀, _, _, _, hweak₀, haction₀⟩ :=
    narrow_gibbs_curve_joint_score hT.le τ_ab U hU hZ ν g hg0 hmass hlaw hFisher_ab
  have hw0 (z : P) : 0 < w z := gibbs_phase_density_pos U hZ z
  have hratio (u : ℝ) (hu : u ∈ Icc 0 T) :
      (fun z => ρ (u, z) / w z) =ᵐ[volume] g (projIcc 0 T hT.le u) := by
    filter_upwards [hd_ab.2.2.2.1 ⟨u, hu⟩] with z hz
    change ρ (u, z) = w z * g ⟨u, hu⟩ z at hz
    rw [projIcc_of_mem hT.le hu, hz]
    exact mul_div_cancel_left₀ _ (hw0 z).ne'
  have hweak_ab := hτ_ac.ae_le hweak
  have hscoreEq : S =ᵐ[τ_ab.prod volume] S₀ := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hS.measurable hS₀.measurable)).mpr
    filter_upwards [hweak_ab, hweak₀, ae_restrict_mem measurableSet_Ioo] with u hu hu₀ hum
    have hweakG₀ := (gibbs_density_ratio_weak_velocity_gradient U hU hZ hu₀).congr_ae
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using
        hratio u (Ioo_subset_Icc_self (hsub hum))) Filter.EventuallyEq.rfl
    have heq := hu.unique hweakG₀
    simp only [Opens.coe_top, Measure.restrict_univ] at heq
    filter_upwards [heq] with z hz
    change (w z)⁻¹ • S (u, z) = (w z)⁻¹ • S₀ (u, z) at hz
    have hc := congrArg (fun v : V => w z • v) hz
    simpa only [smul_smul, mul_inv_cancel₀ (hw0 z).ne', one_smul] using hc
  let A_ab : ℝ≥0∞ := ∫⁻ u, ∫⁻ z, (‖W (u, z)‖₊ : ℝ≥0∞) ^ 2 /
    ENNReal.ofReal (g (projIcc 0 T hT.le u) z) ∂μ ∂τ_ab
  let I_ab : ℝ≥0∞ := ∫⁻ u, velocityFisherInformation U hZ (g (projIcc 0 T hT.le u))
    (hg0 (projIcc 0 T hT.le u)) (hmass (projIcc 0 T hT.le u)) ∂τ_ab
  have hBaction : (∫⁻ p, quadraticAction (ρ p).toNNReal (B p) ∂τ_ab.prod volume) = A_ab :=
    hcurrent_ab.2.2.2.2
  have hSaction : (∫⁻ p, quadraticAction (ρ p).toNNReal (S p) ∂τ_ab.prod volume) = I_ab := by
    calc
      _ = ∫⁻ p, quadraticAction (ρ p).toNNReal (S₀ p) ∂τ_ab.prod volume :=
        lintegral_congr_ae (hscoreEq.mono fun p hp => by rw [hp])
      _ = I_ab := haction₀
  have hBfinite : (∫⁻ p, quadraticAction (ρ p).toNNReal (B p) ∂τ_ab.prod volume) ≠ ⊤ :=
    (hBaction.trans_lt hcontrol_ab).ne
  have hSfinite : (∫⁻ p, quadraticAction (ρ p).toNNReal (S p) ∂τ_ab.prod volume) ≠ ⊤ :=
    (hSaction.trans_lt hFisher_ab).ne
  have hBsq : (∫ p, ‖(Real.sqrt (ρ p))⁻¹ • B p‖ ^ 2 ∂τ_ab.prod volume) = A_ab.toReal := by
    rw [← norm_toLp_sq_eq_integral_norm_sq hBn_ab]
    exact (norm_toLp_inv_sqrt_smul_sq_eq_real_action hd_ab.1.aemeasurable
      (Eventually.of_forall hd_ab.2.1) hcurrent_ab.1.aestronglyMeasurable hBfinite).trans
      (congrArg ENNReal.toReal hBaction)
  have hSsq : (∫ p, ‖(Real.sqrt (ρ p))⁻¹ • S p‖ ^ 2 ∂τ_ab.prod volume) = I_ab.toReal := by
    rw [← norm_toLp_sq_eq_integral_norm_sq hSn_ab]
    exact (norm_toLp_inv_sqrt_smul_sq_eq_real_action hd_ab.1.aemeasurable
      (Eventually.of_forall hd_ab.2.1) hS.aestronglyMeasurable hSfinite).trans
      (congrArg ENNReal.toReal hSaction)
  have hprod := (integrable_inner_and_integral_norm_le_sqrt hBn_ab hSn_ab).2
  rw [hBsq, hSsq] at hprod
  have hpair : ∀ s ∈ Icc a b, ∀ u ∈ Icc a b,
      |H u - H s| ≤ Real.sqrt A_ab.toReal * Real.sqrt I_ab.toReal := by
    intro s hs u hu
    rw [hchain s (Icc_subset_Icc ha hb hs) u (Icc_subset_Icc ha hb hu)]
    have hR := hJ_ab.integral_prod_left
    have hN := hJ_ab.norm.integral_prod_left
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∫ v in uIoc s u, ‖∫ z, inner ℝ ((Real.sqrt (ρ (v, z)))⁻¹ • B (v, z))
            ((Real.sqrt (ρ (v, z)))⁻¹ • S (v, z))‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ = ∫ v in Ioo (min s u) (max s u), ‖∫ z, inner ℝ ((Real.sqrt (ρ (v, z)))⁻¹ • B (v, z))
            ((Real.sqrt (ρ (v, z)))⁻¹ • S (v, z))‖ := by
        rw [uIoc, integral_Ioc_eq_integral_Ioo]
      _ ≤ ∫ v in Ioo a b, ‖∫ z, inner ℝ ((Real.sqrt (ρ (v, z)))⁻¹ • B (v, z))
            ((Real.sqrt (ρ (v, z)))⁻¹ • S (v, z))‖ :=
        integral_mono_measure
          (Measure.restrict_mono_set volume (Ioo_subset_Ioo (le_min hs.1 hu.1) (max_le hs.2 hu.2)))
          (Eventually.of_forall fun _ => norm_nonneg _) hR.norm
      _ ≤ ∫ v in Ioo a b, ∫ z, ‖inner ℝ ((Real.sqrt (ρ (v, z)))⁻¹ • B (v, z))
            ((Real.sqrt (ρ (v, z)))⁻¹ • S (v, z))‖ :=
        integral_mono hR.norm hN (fun _ => norm_integral_le_integral_norm _)
      _ = ∫ p, ‖inner ℝ ((Real.sqrt (ρ p))⁻¹ • B p) ((Real.sqrt (ρ p))⁻¹ • S p)‖
            ∂τ_ab.prod volume :=
        (integral_prod _ hJ_ab.norm).symm
      _ ≤ Real.sqrt A_ab.toReal * Real.sqrt I_ab.toReal := hprod
  have hcont_0T : ContinuousOn H (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using hAC.continuousOn
  have hcont_ab : ContinuousOn H (Icc a b) := hcont_0T.mono (Icc_subset_Icc ha hb)
  have hint_ab : IntervalIntegrable H volume a b :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hab.le] using hcont_ab)
  have hL_pos : 0 < L := sub_pos.mpr hab
  have hE_eq : E_L = (∫ u in a..b, H u) / L := by
    dsimp only [E_L]
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have hosc_ab : |H t - E_L| ≤ Real.sqrt A_ab.toReal * Real.sqrt I_ab.toReal := by
    rw [hE_eq]
    have heq : H t - (∫ u in a..b, H u) / L = (∫ u in a..b, H t - H u) / L := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_ab,
        intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [L]
      field_simp [hL_pos.ne']
    rw [heq, abs_div, abs_of_pos hL_pos]
    apply (div_le_iff₀ hL_pos).mpr
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (f := fun u => H t - H u)
      (C := Real.sqrt A_ab.toReal * Real.sqrt I_ab.toReal) fun u hu => by
      rw [Real.norm_eq_abs]
      exact hpair u (by simpa only [uIcc_of_le hab.le] using uIoc_subset_uIcc hu) t ht
    dsimp only [L]
    rw [abs_of_pos hL_pos] at hbnd
    simpa only [Real.norm_eq_abs] using hbnd
  have hJ_ab_eq : A_ab.toReal = ∫ u in Ioo a b, J_at u := by
    let κ := probabilityCurveKernel hT.le ν
    let f₀ : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    have hd₀ := narrow_curve_joint_density hT.le ν μ g hg0 hmass hlaw
    have hagree (u : ℝ) : (fun z => f₀ (u, z)) =ᵐ[μ] g (projIcc 0 T hT.le u) :=
      Probability.kernel_density_ae_eq_of_withDensity κ μ u
        (integrable_of_integral_eq_one (hmass (projIcc 0 T hT.le u))).aemeasurable
        (hg0 (projIcc 0 T hT.le u)) (hlaw (projIcc 0 T hT.le u))
    have hJ_enn_eq (u : ℝ) :
        (∫⁻ z : P, (‖W (u, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (g (projIcc 0 T hT.le u) z) ∂μ) =
          ∫⁻ z : P, (‖W (u, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f₀ (u, z)) ∂μ :=
      lintegral_congr_ae ((hagree u).mono fun z hz => by dsimp only at hz ⊢; rw [← hz])
    have hJ_enn_meas : Measurable (fun u : ℝ =>
        ∫⁻ z : P, (‖W (u, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (f₀ (u, z)) ∂μ) :=
      ((hW.eNorm.pow_const 2).div hd₀.1.ennreal_ofReal).lintegral_prod_right'
    have hJ_enn_aem : AEMeasurable (fun u => ∫⁻ z : P, (‖W (u, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T hT.le u) z) ∂μ) τ_ab := by
      simpa only [← hJ_enn_eq] using hJ_enn_meas.aemeasurable
    have hJ_lt_ae := ae_lt_top' hJ_enn_aem hcontrol_ab.ne
    have hJ_int := integrable_toReal_of_lintegral_ne_top hJ_enn_aem hcontrol_ab.ne
    have heq1 : (∫⁻ u, ENNReal.ofReal (J_at u) ∂τ_ab) = A_ab := by
      refine lintegral_congr_ae ?_
      filter_upwards [hJ_lt_ae] with u hu
      exact ENNReal.ofReal_toReal hu.ne
    have h2 : ENNReal.ofReal (∫ u in Ioo a b, J_at u) = ∫⁻ u, ENNReal.ofReal (J_at u) ∂τ_ab :=
      ofReal_integral_eq_lintegral_ofReal hJ_int (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    rw [← h2] at heq1
    rw [← heq1, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  have hI_ab_eq : I_ab.toReal = ∫ u in Ioo a b, I_at u := by
    have hF_aem := narrow_curve_fisher_aemeasurable hT.le τ_ab U hU hZ ν g hg0 hmass hlaw
    have hF_lt_ae := ae_lt_top' hF_aem hFisher_ab.ne
    have hF_int := integrable_toReal_of_lintegral_ne_top hF_aem hFisher_ab.ne
    have heq1 : (∫⁻ u, ENNReal.ofReal (I_at u) ∂τ_ab) = I_ab := by
      refine lintegral_congr_ae ?_
      filter_upwards [hF_lt_ae] with u hu
      exact ENNReal.ofReal_toReal hu.ne
    have h2 : ENNReal.ofReal (∫ u in Ioo a b, I_at u) = ∫⁻ u, ENNReal.ofReal (I_at u) ∂τ_ab :=
      ofReal_integral_eq_lintegral_ofReal hF_int (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    rw [← h2] at heq1
    rw [← heq1, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  have hscale : Real.sqrt A_ab.toReal * Real.sqrt I_ab.toReal = L * Real.sqrt (J_L * I_L) := by
    dsimp only [J_L, I_L]
    rw [← hJ_ab_eq, ← hI_ab_eq, div_mul_div_comm,
      Real.sqrt_div (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      Real.sqrt_mul_self hL_pos.le, Real.sqrt_mul ENNReal.toReal_nonneg]
    field_simp [hL_pos.ne']
  exact hosc_ab.trans_eq hscale

end SubintervalEstimates

section BoundaryFreeLSI

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- Subinterval LSI on `[a, b] ⊆ [0, T]` with length `L = b - a < 2 / √ρ_T2`,
for a fixed cutoff `(χ, C_cut)` from `exists_uniform_time_cutoff` and fixed finite-action control `W`. -/
private theorem window_lsi_of_length_lt
    {χ : ℝ → ℝ} {C_cut : ℝ} (hC_cut : 0 < C_cut)
    (hχ_rescale : ∀ L : ℝ, 0 < L →
      ContDiff ℝ ∞ (timeRescale L χ) ∧ HasCompactSupport (timeRescale L χ) ∧
      tsupport (timeRescale L χ) ⊆ Set.Ioo 0 L ∧
      (∀ t, 0 ≤ timeRescale L χ t ∧ timeRescale L χ t ≤ C_cut / L) ∧
      Integrable (timeRescale L χ) ∧
      (∫ t in Set.Ioo 0 L, timeRescale L χ t) = 1 ∧
      Integrable (fun t => (timeRescale L χ t) ^ 2) ∧
      Integrable (fun t => (deriv (timeRescale L χ) t) ^ 2) ∧
      (∫ t in Set.Ioo 0 L, (timeRescale L χ t) ^ 2) ≤ C_cut / L ∧
      (∫ t in Set.Ioo 0 L, (deriv (timeRescale L χ) t) ^ 2) ≤ C_cut / L ^ 3)
    {T : ℝ} (hT : 0 < T) (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : K ≤ 0) (hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v)
    {ρ_T2 : ℝ} (hρ_T2 : 0 < ρ_T2)
    (hT2 : ∀ σ : ProbabilityMeasure V,
      transportCost 2 σ ⟨gibbsMeasure volume U hZ, isProbabilityMeasure_gibbsMeasure hZ⟩ ≤
        ENNReal.ofReal (2 / ρ_T2) * klDiv (σ : Measure V) (gibbsMeasure volume U hZ))
    (hα : 0 < 1 + K / ρ_T2)
    (ν : C(Icc 0 T, ProbabilityMeasure P)) (g : Icc 0 T → P → ℝ)
    (hg0 : ∀ s, ∀ᵐ z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V), 0 ≤ g s z)
    (hmass : ∀ s, (∫ z, g s z ∂(gibbsMeasure volume U hZ).prod (stdGaussian V)) = 1)
    (hν : ∀ s, (ν s : Measure P) =
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity (fun z => ENNReal.ofReal (g s z)))
    (hμ2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) < ⊤)
    (hinitial2 : (∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂(ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)) < ⊤)
    (hinitialEntropy : klDiv (ν ⟨0, ⟨le_rfl, hT.le⟩⟩ : Measure P)
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)) < ⊤)
    (hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
      (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))
      ∂volume.restrict (Ioo 0 T)) < ⊤)
    (W : Z → V) (hW_m : Measurable W)
    (hW_ctrl : (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc 0 T hT.le t) z)
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian V)) ∂volume.restrict (Ioo 0 T)) < ⊤)
    (hW_pde :
      let κ := probabilityCurveKernel hT.le ν
      let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
      let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
      let w : P → ℝ := fun z =>
        (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
      let ρ : Z → ℝ := fun p => w p.2 * f p
      let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
      let J_curr : Z → Z := fun p => (ρ p, (ρ p • p.2.2, -ρ p • gradient U p.2.1 + w p.2 • W p))
      LocallyIntegrableOn J_curr Ω volume ∧
        ∀ φ : 𝓓(Ω, ℝ), (∫ p in Ω, fderiv ℝ φ p (J_curr p)) = 0)
    (T_opt : Icc 0 T → V → V)
    (hT_meas : ∀ s : Icc 0 T, Measurable (T_opt s))
    (hT_push : ∀ s : Icc 0 T, ((ν s).map Prod.fst : Measure V).map (T_opt s) = gibbsMeasure volume U hZ)
    (hT_opt : ∀ s : Icc 0 T,
      (∫⁻ x : V, edist x (T_opt s x) ^ (2 : ℝ) ∂((ν s).map Prod.fst : Measure V)) =
        transportCost 2 ((ν s).map Prod.fst)
          ⟨gibbsMeasure volume U hZ, isProbabilityMeasure_gibbsMeasure hZ⟩)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hL_lt : b - a < 2 / Real.sqrt ρ_T2) :
    let μ_X := gibbsMeasure volume U hZ
    let μ := μ_X.prod (stdGaussian V)
    let H_tot_ext : ℝ → ℝ := fun t => (klDiv (ν (projIcc 0 T hT.le t) : Measure P) μ).toReal
    let J_at : ℝ → ℝ := fun t =>
      (∫⁻ z : P, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ).toReal
    let I_at : ℝ → ℝ := fun t =>
      (velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
        (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))).toReal
    let L := b - a
    let α := 1 + K / ρ_T2
    ∫ t in Ioo a b, H_tot_ext t ≤
      ((3 + 7 * C_cut) / α ^ 2) *
        (max 1 (1 / (ρ_T2 * L ^ 2)) * (∫ t in Ioo a b, I_at t) +
          ρ_T2⁻¹ * (∫ t in Ioo a b, J_at t)) := by
  intro μ_X μ H_tot_ext J_at I_at L α
  let μ_X_pm : ProbabilityMeasure V := ⟨μ_X, isProbabilityMeasure_gibbsMeasure hZ⟩
  have hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(μ_X_pm : Measure V)) < ⊤ := by
    change (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂μ_X) < ⊤
    have hfst : μ_X = μ.fst := (Measure.fst_prod (μ := μ_X) (ν := stdGaussian V)).symm
    rw [hfst, Measure.fst, lintegral_map (by fun_prop) measurable_fst]
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hμ2
    rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
  have hσ_ent : klDiv (μ_X_pm : Measure V) μ_X ≠ ⊤ := by
    change klDiv μ_X μ_X ≠ ⊤; simp [klDiv_self]
  have hcompW := finite_action_comparison T hT.le U hU hZ K hHessian hμ2 ν g hg0 hmass hν
    hinitial2 hinitialEntropy W hW_m hW_ctrl hFisher hW_pde
  have hmainW := (hcompW.2.2 μ_X_pm hσ2 hσ_ent).2 T_opt hT_meas hT_push hT_opt
  have hkl_finite : ∀ s : Icc 0 T,
      klDiv (ν s : Measure P) μ ≠ ⊤ ∧ klDiv ((ν s).map Prod.fst : Measure V) μ_X ≠ ⊤ :=
    hmainW.2.2.2.2.2.2.1
  have hvel := avg_velocity_entropy_hwi_and_lsi T hT U hU hZ ν g hg0 hmass hν hFisher hkl_finite
  have hCtrl_bd := abs_ctrl_le_sqrt_transportCost_mul_action T hT U hZ ν g hg0 hmass hν
    hcompW.1.1 W hW_m hW_ctrl μ_X_pm hσ2 T_opt hT_meas hT_push hT_opt hmainW.1
    hmainW.2.2.2.2.2.2.2.1.2.2.2
  have hC_bd := ae_abs_current_le_sqrt_transportCost_mul_fisher T hT U hU hZ ν g hg0 hmass hν
    hcompW.1.1 hFisher μ_X_pm hσ2 T_opt hT_meas hT_push hT_opt
  have hPDE_zero :
      let κ := probabilityCurveKernel hT.le ν
      let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
      let w : P → ℝ := fun z =>
        (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
      let ρ : Z → ℝ := fun p => w p.2 * f p
      let B : Z → V := fun p => w p.2 • W p
      let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
      HasWeakDivergenceZero Ω volume
        (fun p => (ρ p, (ρ p • p.2.2, -(ρ p • gradient U p.2.1) + B p))) := by
    have hJ_eq : (fun p : Z =>
        let κ := probabilityCurveKernel hT.le ν
        let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
        let w : P → ℝ := fun z =>
          (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
        let ρ : Z → ℝ := fun p => w p.2 * f p
        (ρ p, (ρ p • p.2.2, -(ρ p • gradient U p.2.1) + w p.2 • W p))) =
        (fun p : Z =>
        let κ := probabilityCurveKernel hT.le ν
        let f : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
        let w : P → ℝ := fun z =>
          (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
        let ρ : Z → ℝ := fun p => w p.2 * f p
        (ρ p, (ρ p • p.2.2, -ρ p • gradient U p.2.1 + w p.2 • W p))) := by
      funext p; simp only [neg_smul]
    change HasWeakDivergenceZero _ volume _
    change LocallyIntegrableOn _ _ _ ∧ ∀ φ, _ = 0
    rw [hJ_eq]
    exact hW_pde
  have hosc := subinterval_entropy_oscillation hT U hU hZ hHessian ν g hg0 hmass hν
    hinitialEntropy W hW_m hW_ctrl hFisher hPDE_zero ha hab hb
  have hL_pos : 0 < L := sub_pos.mpr hab
  have hsub : Ioo a b ⊆ Ioo 0 T := Ioo_subset_Ioo ha hb
  have hτ_le : volume.restrict (Ioo a b) ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono hsub le_rfl
  let H_x_ext : ℝ → ℝ := fun t => (klDiv ((ν (projIcc 0 T hT.le t)).map Prod.fst : Measure V) μ_X).toReal
  let H_v_ext : ℝ → ℝ := fun t => H_tot_ext t - H_x_ext t
  let Wx_sq_at : ℝ → ℝ := fun t =>
    (transportCost 2 ((ν (projIcc 0 T hT.le t)).map Prod.fst) μ_X_pm).toReal
  let D_ext : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Wx_sq_at t
  let C_ext : ℝ → ℝ := fun t =>
    ∫ z : P, ⟪z.2, z.1 - T_opt (projIcc 0 T hT.le t) z.1⟫ ∂(ν (projIcc 0 T hT.le t) : Measure P)
  let Ctrl_ext : ℝ → ℝ := fun t =>
    ∫ z : P, ⟪W (t, z), z.1 - T_opt (projIcc 0 T hT.le t) z.1⟫ ∂μ
  have hHtot_int : IntegrableOn H_tot_ext (Ioo a b) volume :=
    hmainW.2.2.2.2.2.2.2.1.1.mono_set hsub
  have hHx_int : IntegrableOn H_x_ext (Ioo a b) volume :=
    hmainW.2.2.2.2.2.2.2.1.2.1.mono_set hsub
  have hHv_int : IntegrableOn H_v_ext (Ioo a b) volume :=
    hmainW.2.2.2.2.2.2.2.1.2.2.1.mono_set hsub
  have hCtrl_int : IntegrableOn Ctrl_ext (Ioo a b) volume :=
    hmainW.2.2.2.2.2.2.2.1.2.2.2.mono_set hsub
  have hWx_int : IntegrableOn Wx_sq_at (Ioo a b) volume := hCtrl_bd.2.1.mono_set hsub
  have hJ_int : IntegrableOn J_at (Ioo a b) volume := hCtrl_bd.2.2.1.mono_set hsub
  have hI_int : IntegrableOn I_at (Ioo a b) volume := hvel.2.2.1.mono_set hsub
  have hC_cont_ab : ContinuousOn C_ext (Icc a b) :=
    (hmainW.2.1.comp continuous_projIcc).continuousOn.mono (Icc_subset_Icc ha hb)
  have hC_int : IntegrableOn C_ext (Ioo a b) volume :=
    hC_cont_ab.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  let E_L : ℝ := (∫ t in Ioo a b, H_tot_ext t) / L
  let J_L : ℝ := (∫ t in Ioo a b, J_at t) / L
  let I_L : ℝ := (∫ t in Ioo a b, I_at t) / L
  let osc_L : ℝ := L * Real.sqrt (J_L * I_L)
  let M_L : ℝ := E_L + osc_L
  have hE_nn : 0 ≤ E_L := div_nonneg (integral_nonneg fun _ => ENNReal.toReal_nonneg) hL_pos.le
  have hJ_nn : 0 ≤ J_L := div_nonneg (integral_nonneg fun _ => ENNReal.toReal_nonneg) hL_pos.le
  have hI_nn : 0 ≤ I_L := div_nonneg (integral_nonneg fun _ => ENNReal.toReal_nonneg) hL_pos.le
  have hosc_nn : 0 ≤ osc_L := mul_nonneg hL_pos.le (Real.sqrt_nonneg _)
  have hM_nn : 0 ≤ M_L := add_nonneg hE_nn hosc_nn
  let η : ℝ → ℝ := fun t => timeRescale L χ (t - a)
  obtain ⟨hη_cd, hη_cd2, hη_ts_ab, hη_hc, hη_bd, hη_zero, hdη_zero, hη_mass, hη_sq_bd, hdη_sq_bd,
    hη_sq_int, hdη_cont, hdη_sq_int, M_d, _hM_d_nn, hdη_bd⟩ :=
    window_shifted_time_cutoff hχ_rescale hab
  have hη_ts_0T : tsupport η ⊆ Ioo 0 T := hη_ts_ab.trans hsub
  have htest := (hmainW.2.2.2.2.2.2.2.2.2 η hη_cd2 hη_hc hη_ts_0T (fun t => (hη_bd t).1)).2
  have hkl0 : (klDiv (μ_X_pm : Measure V) μ_X).toReal = 0 := by
    change (klDiv μ_X μ_X).toReal = 0; simp [klDiv_self]
  change (-∫ t in Ioo 0 T, C_ext t * deriv η t) +
      ∫ t in Ioo 0 T, (H_tot_ext t - (klDiv (μ_X_pm : Measure V) μ_X).toReal + K * D_ext t) * η t ≤
    ∫ t in Ioo 0 T, (3 * H_v_ext t + Ctrl_ext t) * η t at htest
  simp only [hkl0, sub_zero] at htest
  have hrestrict_eq (F ψ : ℝ → ℝ) (hψ_zero : ∀ t ∉ Ioo a b, ψ t = 0) :
      (∫ t in Ioo 0 T, F t * ψ t) = ∫ t in Ioo a b, F t * ψ t := by
    have h1 : (∫ t in Ioo 0 T, F t * ψ t) = ∫ t : ℝ, F t * ψ t :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
        rw [hψ_zero t fun hm => ht (hsub hm), mul_zero]
    have h2 : (∫ t in Ioo a b, F t * ψ t) = ∫ t : ℝ, F t * ψ t :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
        rw [hψ_zero t ht, mul_zero]
    exact h1.trans h2.symm
  rw [hrestrict_eq C_ext (deriv η) (fun t ht => hdη_zero t ht),
    hrestrict_eq (fun t => H_tot_ext t + K * D_ext t) η (fun t ht => hη_zero t ht),
    hrestrict_eq (fun t => 3 * H_v_ext t + Ctrl_ext t) η (fun t ht => hη_zero t ht)] at htest
  -- Pointwise bounds a.e. on `Ioo a b`:
  have hT2_pt : ∀ t ∈ Ioo a b, Wx_sq_at t ≤ (2 / ρ_T2) * H_x_ext t := fun t _ => by
    let ts := projIcc 0 T hT.le t
    have ht2 := hT2 ((ν ts).map Prod.fst)
    have hfin : ENNReal.ofReal (2 / ρ_T2) * klDiv ((ν ts).map Prod.fst : Measure V) μ_X ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hkl_finite ts).2
    have htr := ENNReal.toReal_mono hfin ht2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
    exact htr
  have hτ_ac : volume.restrict (Ioo a b) ≪ volume.restrict (Ioo 0 T) :=
    Measure.AbsolutelyContinuous.mk fun s _ hs => le_antisymm ((hτ_le s).trans hs.le) bot_le
  have hvel_ab := hτ_ac.ae_le hvel.2.2.2.2.2.1
  have hCtrl_ab := hτ_ac.ae_le hCtrl_bd.2.2.2.2.1
  have hC_ab := hτ_ac.ae_le hC_bd
  have hWx_ML : ∀ᵐ t ∂volume.restrict (Ioo a b), Wx_sq_at t ≤ (2 / ρ_T2) * M_L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hvel_ab] with t ht hv
    have ht_cc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hH_le : H_tot_ext t ≤ M_L := by
      have ho := hosc t ht_cc
      dsimp only [M_L, E_L, osc_L] at *
      linarith [(abs_le.mp ho).2]
    have hHx_le : H_x_ext t ≤ M_L := by
      have h0 : 0 ≤ H_v_ext t := hv.1
      dsimp only [H_v_ext] at h0
      linarith
    exact (hT2_pt t ht).trans (mul_le_mul_of_nonneg_left hHx_le (by positivity))
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    linarith [div_nonpos_of_nonpos_of_nonneg hK hρ_T2.le]
  have hLHS_int : IntegrableOn (fun t => H_tot_ext t * η t) (Ioo a b) volume :=
    (hHtot_int.norm.const_mul (C_cut / L)).mono'
      (hHtot_int.aestronglyMeasurable.mul hη_cd.continuous.measurable.aestronglyMeasurable)
      (by filter_upwards with t
          rw [norm_mul, Real.norm_of_nonneg (hη_bd t).1, mul_comm]
          exact mul_le_mul_of_nonneg_right (hη_bd t).2 (norm_nonneg _))
  have hKD_int : IntegrableOn (fun t => K * D_ext t * η t) (Ioo a b) volume :=
    (((hWx_int.const_mul (1 / 2 : ℝ)).const_mul K).norm.const_mul (C_cut / L)).mono'
      (((hWx_int.const_mul (1 / 2 : ℝ)).const_mul K).aestronglyMeasurable.mul
        hη_cd.continuous.measurable.aestronglyMeasurable)
      (by filter_upwards with t
          rw [norm_mul, Real.norm_of_nonneg (hη_bd t).1, mul_comm]
          exact mul_le_mul_of_nonneg_right (hη_bd t).2 (norm_nonneg _))
  have h3Hv_int : IntegrableOn (fun t => 3 * H_v_ext t * η t) (Ioo a b) volume :=
    ((hHv_int.const_mul 3).norm.const_mul (C_cut / L)).mono'
      ((hHv_int.const_mul 3).aestronglyMeasurable.mul hη_cd.continuous.measurable.aestronglyMeasurable)
      (by filter_upwards with t
          rw [norm_mul, Real.norm_of_nonneg (hη_bd t).1, mul_comm]
          exact mul_le_mul_of_nonneg_right (hη_bd t).2 (norm_nonneg _))
  have hCtrlη_int : IntegrableOn (fun t => Ctrl_ext t * η t) (Ioo a b) volume :=
    (hCtrl_int.norm.const_mul (C_cut / L)).mono'
      (hCtrl_int.aestronglyMeasurable.mul hη_cd.continuous.measurable.aestronglyMeasurable)
      (by filter_upwards with t
          rw [norm_mul, Real.norm_of_nonneg (hη_bd t).1, mul_comm]
          exact mul_le_mul_of_nonneg_right (hη_bd t).2 (norm_nonneg _))
  have hCdη_int : IntegrableOn (fun t => C_ext t * deriv η t) (Ioo a b) volume :=
    (hC_int.norm.const_mul M_d).mono'
      (hC_int.aestronglyMeasurable.mul hdη_cont.measurable.aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [norm_mul, Real.norm_eq_abs (deriv η t), mul_comm]
          exact mul_le_mul_of_nonneg_right (hdη_bd t ht) (norm_nonneg _))
  -- Split integrals in `htest`:
  have hLHS_split : (∫ t in Ioo a b, (H_tot_ext t + K * D_ext t) * η t) =
      (∫ t in Ioo a b, H_tot_ext t * η t) + ∫ t in Ioo a b, K * D_ext t * η t := by
    rw [← integral_add hLHS_int hKD_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_; ring
  have hRHS_split : (∫ t in Ioo a b, (3 * H_v_ext t + Ctrl_ext t) * η t) =
      (∫ t in Ioo a b, 3 * H_v_ext t * η t) + ∫ t in Ioo a b, Ctrl_ext t * η t := by
    rw [← integral_add h3Hv_int hCtrlη_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_; ring
  rw [hLHS_split, hRHS_split] at htest
  -- Lower bound on `∫ (H_tot_ext + K * D_ext) * η`:
  have hlow_KD : α * (E_L - osc_L) ≤
      (∫ t in Ioo a b, H_tot_ext t * η t) + ∫ t in Ioo a b, K * D_ext t * η t := by
    have hpt : ∀ᵐ t ∂volume.restrict (Ioo a b),
        α * (E_L - osc_L) * η t ≤ (H_tot_ext t + K * D_ext t) * η t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hvel_ab] with t ht hv
      have hosc_low : E_L - osc_L ≤ H_tot_ext t := by
        have ho := hosc t (Ioo_subset_Icc_self ht)
        dsimp only [E_L, osc_L] at *
        linarith [(abs_le.mp ho).1]
      have hKD_ge : (K / ρ_T2 : ℝ) * H_x_ext t ≤ K * D_ext t := by
        have hmul := mul_le_mul_of_nonpos_left (hT2_pt t ht) hK
        have heq1 : K * ((2 / ρ_T2) * H_x_ext t) = 2 * ((K / ρ_T2) * H_x_ext t) := by ring
        have heq2 : K * Wx_sq_at t = 2 * (K * D_ext t) := by dsimp only [D_ext]; ring
        linarith [hmul, heq1, heq2]
      have h0_Hv : 0 ≤ H_v_ext t := hv.1
      have h_core : α * H_tot_ext t ≤ H_tot_ext t + K * D_ext t := by
        have hHx_eq : H_x_ext t = H_tot_ext t - H_v_ext t := by dsimp only [H_v_ext]; ring
        have h1 : α * H_x_ext t ≤ H_x_ext t + K * D_ext t := by
          have : α * H_x_ext t = H_x_ext t + (K / ρ_T2) * H_x_ext t := by dsimp only [α]; ring
          linarith
        have h2 : α * H_v_ext t ≤ H_v_ext t := by
          nlinarith [hα_le1, h0_Hv]
        linarith [h1, h2, hHx_eq]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hosc_low hα.le).trans h_core)
        (hη_bd t).1
    have hconst_int : IntegrableOn (fun t => α * (E_L - osc_L) * η t) (Ioo a b) volume :=
      ((hη_cd.continuous.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _)
    have hle := integral_mono_ae hconst_int (hLHS_int.add hKD_int)
      (hpt.mono fun t ht => ht.trans_eq (add_mul _ _ _))
    have hconst_eq : (∫ t in Ioo a b, α * (E_L - osc_L) * η t) = α * (E_L - osc_L) := by
      rw [integral_const_mul, hη_mass, mul_one]
    have hsum_eq : (∫ t in Ioo a b, H_tot_ext t * η t + K * D_ext t * η t) =
        (∫ t in Ioo a b, H_tot_ext t * η t) + ∫ t in Ioo a b, K * D_ext t * η t :=
      integral_add hLHS_int hKD_int
    change (∫ t in Ioo a b, α * (E_L - osc_L) * η t) ≤
        ∫ t in Ioo a b, H_tot_ext t * η t + K * D_ext t * η t at hle
    linarith [hle, hconst_eq, hsum_eq]
  -- Upper bound on `∫ 3 * H_v_ext * η`:
  have hup_vel : (∫ t in Ioo a b, 3 * H_v_ext t * η t) ≤ (3 / 2 : ℝ) * C_cut * I_L := by
    have hpt : ∀ᵐ t ∂volume.restrict (Ioo a b),
        3 * H_v_ext t * η t ≤ (3 / 2 : ℝ) * (C_cut / L) * I_at t := by
      filter_upwards [hvel_ab] with t hv
      have h1 : H_v_ext t ≤ (1 / 2 : ℝ) * I_at t := hv.2.1
      have h2 : 3 * H_v_ext t * η t ≤ 3 * ((1 / 2 : ℝ) * I_at t) * (C_cut / L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) (hη_bd t).2 (hη_bd t).1
          (by have := hv.1; linarith)
      linarith
    have hle := integral_mono_ae h3Hv_int (hI_int.const_mul ((3 / 2 : ℝ) * (C_cut / L))) hpt
    rw [integral_const_mul] at hle
    have heq : (3 / 2 : ℝ) * (C_cut / L) * ∫ t in Ioo a b, I_at t = (3 / 2 : ℝ) * C_cut * I_L := by
      dsimp only [I_L]; field_simp [hL_pos.ne']
    exact hle.trans_eq heq
  -- Upper bound on `∫ Ctrl_ext * η`:
  have hup_Ctrl : (∫ t in Ioo a b, Ctrl_ext t * η t) ≤
      Real.sqrt (M_L * (2 * C_cut * J_L / ρ_T2)) :=
    window_cauchy_schwarz_sqrt_bound hM_nn hρ_T2 hL_pos hJ_nn
      (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
      hWx_int hJ_int hCtrlη_int hη_cd.continuous.measurable.aestronglyMeasurable hη_sq_int
      (fun t _ => by rw [abs_of_nonneg (hη_bd t).1]; exact (hη_bd t).2)
      hη_sq_bd hWx_ML hCtrl_ab
      (by dsimp only [J_L]; exact (mul_div_cancel₀ _ hL_pos.ne').symm)
      (by dsimp only [L]; field_simp [hL_pos.ne', hρ_T2.ne'])
  -- Upper bound on `∫ C_ext * deriv η`:
  have hup_C : (∫ t in Ioo a b, C_ext t * deriv η t) ≤
      Real.sqrt (M_L * (2 * C_cut * I_L / (ρ_T2 * L ^ 2))) :=
    window_cauchy_schwarz_sqrt_bound hM_nn hρ_T2 hL_pos hI_nn
      (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
      hWx_int hI_int hCdη_int hdη_cont.measurable.aestronglyMeasurable hdη_sq_int
      hdη_bd hdη_sq_bd hWx_ML hC_ab
      (by dsimp only [I_L]; exact (mul_div_cancel₀ _ hL_pos.ne').symm)
      (by dsimp only [L]; field_simp [hL_pos.ne', hρ_T2.ne'])
  have hEL_final : E_L ≤ ((3 + 7 * C_cut) / α ^ 2) *
      (max 1 (1 / (ρ_T2 * L ^ 2)) * I_L + ρ_T2⁻¹ * J_L) :=
    window_lsi_algebra_bound hC_cut hL_pos hρ_T2 hK hα hL_lt hE_nn hJ_nn hI_nn
      htest hlow_KD hup_vel hup_Ctrl hup_C
  have hmul_L := mul_le_mul_of_nonneg_right hEL_final hL_pos.le
  have hE_mul : E_L * L = ∫ t in Ioo a b, H_tot_ext t := by
    dsimp only [E_L]; exact div_mul_cancel₀ _ hL_pos.ne'
  have hI_mul : I_L * L = ∫ t in Ioo a b, I_at t := by
    dsimp only [I_L]; exact div_mul_cancel₀ _ hL_pos.ne'
  have hJ_mul : J_L * L = ∫ t in Ioo a b, J_at t := by
    dsimp only [J_L]; exact div_mul_cancel₀ _ hL_pos.ne'
  calc
    ∫ t in Ioo a b, H_tot_ext t = E_L * L := hE_mul.symm
    _ ≤ ((3 + 7 * C_cut) / α ^ 2) *
          (max 1 (1 / (ρ_T2 * L ^ 2)) * I_L + ρ_T2⁻¹ * J_L) * L := hmul_L
    _ = ((3 + 7 * C_cut) / α ^ 2) *
          (max 1 (1 / (ρ_T2 * L ^ 2)) * (∫ t in Ioo a b, I_at t) +
            ρ_T2⁻¹ * (∫ t in Ioo a b, J_at t)) := by
      rw [← hI_mul, ← hJ_mul]; ring

end BoundaryFreeLSI

/-- **Theorem 5.2** (`thm:long-lsi`): Boundary-free space-time LSI on arbitrary
positive time intervals `(0, T)` with a universal constant `C > 0` (independent
of `d`, `T`, `U`, `K`, `ρ_T2`, and the path) and optimal `T⁻²` short-time scaling. -/
theorem space_time_lsi_boundary_free :
    ∃ C : ℝ, 0 < C ∧
    ∀ {d : ℕ} (T : ℝ) (_hT : 0 < T)
      (U : EuclideanSpace ℝ (Fin d) → ℝ) (_hU : ContDiff ℝ ∞ U)
      (hZ : Integrable (fun x => Real.exp (-U x)) volume)
      (K : ℝ) (_hK : K ≤ 0)
      (_hHessian : ∀ x v, K * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ U) x v) v)
      (ρ_T2 : ℝ) (_hρ_T2 : 0 < ρ_T2)
      (_hα : 0 < 1 + K / ρ_T2),
    let μ_X : Measure (EuclideanSpace ℝ (Fin d)) := gibbsMeasure volume U hZ
    let κ_v : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
    let μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := μ_X.prod κ_v
    let τ : Measure ℝ := (ENNReal.ofReal T)⁻¹ • volume.restrict (Ioo 0 T)
    let μ_X_pm : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
      ⟨μ_X, isProbabilityMeasure_gibbsMeasure hZ⟩
    (_hT2 : ∀ σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      transportCost 2 σ μ_X_pm ≤
        ENNReal.ofReal (2 / ρ_T2) * klDiv (σ : Measure (EuclideanSpace ℝ (Fin d))) μ_X) →
    ∀ (_hμ2 : (∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂μ) < ⊤)
      (ν : C(Icc 0 T, ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
      (g : Icc 0 T → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ)
      (hg0 : ∀ s, ∀ᵐ z ∂μ, 0 ≤ g s z)
      (hmass : ∀ s, (∫ z, g s z ∂μ) = 1)
      (_hν : ∀ s, (ν s : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
        μ.withDensity (fun z => ENNReal.ofReal (g s z)))
      (_hinitial2 : (∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
        ∂(ν ⟨0, ⟨le_rfl, _hT.le⟩⟩ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) < ⊤)
      (_hinitialEntropy : klDiv
        (ν ⟨0, ⟨le_rfl, _hT.le⟩⟩ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) μ < ⊤)
      (_hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T _hT.le t))
        (hg0 (projIcc 0 T _hT.le t)) (hmass (projIcc 0 T _hT.le t))
        ∂volume.restrict (Ioo 0 T)) < ⊤),
    let κ := probabilityCurveKernel _hT.le ν
    let f : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ := fun p => w p.2 * f p
    let Ω : Opens (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
      ⟨Ioo 0 T ×ˢ (univ : Set _), isOpen_Ioo.prod isOpen_univ⟩
    let J_curr : (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d)) →
        ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
        ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      fun W p => (ρ p, (ρ p • p.2.2, -ρ p • gradient U p.2.1 + w p.2 • W p))
    let Admissible : (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d)) → Prop :=
      fun W => Measurable W ∧ LocallyIntegrableOn (J_curr W) Ω volume ∧
        ∀ φ : 𝓓(Ω, ℝ), (∫ p in Ω, fderiv ℝ φ p (J_curr W p)) = 0
    let Action : (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun W =>
      (ENNReal.ofReal T)⁻¹ * ∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (g (projIcc 0 T _hT.le t) z) ∂μ ∂volume.restrict (Ioo 0 T)
    let A_T : ℝ≥0∞ := ⨅ (W : _) (_ : Admissible W), Action W
    let I_v_T : ℝ := ((∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T _hT.le t))
      (hg0 (projIcc 0 T _hT.le t)) (hmass (projIcc 0 T _hT.le t))
      ∂volume.restrict (Ioo 0 T)).toReal) / T
    let α := 1 + K / ρ_T2
    (∃ W₀, Admissible W₀ ∧ Action W₀ < ⊤) →
    klDiv (τ ⊗ₘ κ) (τ.prod μ) < ⊤ ∧
    A_T < ⊤ ∧
    (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal ≤
      (C / α ^ 2) * (max 1 (1 / (ρ_T2 * T ^ 2)) * I_v_T + ρ_T2⁻¹ * A_T.toReal) := by
  obtain ⟨χ, C_cut, hC_pos, _, _, _, _, _, hχ_rescale⟩ := exists_uniform_time_cutoff
  refine ⟨3 + 7 * C_cut, by positivity, ?_⟩
  intro d T hT U hU hZ K hK hHessian ρ_T2 hρ_T2 hα μ_X κ_v μ τ μ_X_pm hT2
    hμ2 ν g hg0 hmass hν hinitial2 hinitialEntropy hFisher κ f w ρ Ω J_curr Admissible Action
    A_T I_v_T α ⟨W₀, hW₀_adm, hW₀_act⟩
  let V := EuclideanSpace ℝ (Fin d)
  let P := V × V
  let Z := ℝ × P
  have hσ2 : (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂(μ_X_pm : Measure V)) < ⊤ := by
    change (∫⁻ y : V, ‖y‖ₑ ^ (2 : ℝ) ∂μ_X) < ⊤
    have hfst : μ_X = μ.fst := (Measure.fst_prod (μ := μ_X) (ν := κ_v)).symm
    rw [hfst, Measure.fst, lintegral_map (by fun_prop) measurable_fst]
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hμ2
    rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
  have hσ_ent : klDiv (μ_X_pm : Measure V) μ_X ≠ ⊤ := by
    change klDiv μ_X μ_X ≠ ⊤; simp [klDiv_self]
  have hmain_hwi := space_time_hwi T hT U hU hZ K hHessian hμ2 ν g hg0 hmass hν
    hinitial2 hinitialEntropy hFisher ⟨W₀, hW₀_adm, hW₀_act⟩
  obtain ⟨T_opt, hT_opt_ex⟩ := hmain_hwi.2.2.1
  have hT_meas : ∀ t : Icc 0 T, Measurable (T_opt t) := fun t => (hT_opt_ex t).1
  have hT_push : ∀ t : Icc 0 T, ((ν t).map Prod.fst : Measure V).map (T_opt t) = μ_X :=
    fun t => (hT_opt_ex t).2.1
  have hT_opt : ∀ t : Icc 0 T,
      (∫⁻ x : V, edist x (T_opt t x) ^ (2 : ℝ) ∂((ν t).map Prod.fst : Measure V)) =
        transportCost 2 ((ν t).map Prod.fst) μ_X_pm := fun t => (hT_opt_ex t).2.2
  obtain ⟨_hC_cont, hkl_lt, hkl_avg, hAT_lt, _hWv_int, _hWx_int, _hHWI⟩ :=
    hmain_hwi.2.2.2 T_opt hT_meas hT_push hT_opt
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
  have hmain₀ := (hcomp₀.2.2 μ_X_pm hσ2 hσ_ent).2 T_opt hT_meas hT_push hT_opt
  have hkl_finite : ∀ s : Icc 0 T,
      klDiv (ν s : Measure P) μ ≠ ⊤ ∧ klDiv ((ν s).map Prod.fst : Measure V) μ_X ≠ ⊤ :=
    hmain₀.2.2.2.2.2.2.1
  have hvel := avg_velocity_entropy_hwi_and_lsi T hT U hU hZ ν g hg0 hmass hν hFisher hkl_finite
  let N : ℕ := max 1 ⌊Real.sqrt ρ_T2 * T⌋₊
  have hN_pos : 0 < N := max_one_floor_pos (Real.sqrt ρ_T2 * T)
  let L : ℝ := T / (N : ℝ)
  obtain ⟨hL_pos, hL_lt⟩ := equal_partition_length_bounds hρ_T2 hT
  have hmax_coef := equal_partition_max_coefficient hρ_T2 hT
  change max 1 (1 / (ρ_T2 * L ^ 2)) = max 1 (1 / (ρ_T2 * T ^ 2)) at hmax_coef
  let H_tot_ext : ℝ → ℝ := fun t => (klDiv (ν (projIcc 0 T hT.le t) : Measure P) μ).toReal
  let I_at : ℝ → ℝ := fun t =>
    (velocityFisherInformation U hZ (g (projIcc 0 T hT.le t))
      (hg0 (projIcc 0 T hT.le t)) (hmass (projIcc 0 T hT.le t))).toReal
  have hHtot_int_0T : IntegrableOn H_tot_ext (Ioo 0 T) volume :=
    hmain₀.2.2.2.2.2.2.2.1.1
  have hI_int_0T : IntegrableOn I_at (Ioo 0 T) volume := hvel.2.2.1
  have htot_avg : (∫ t in Ioo 0 T, H_tot_ext t) / T = (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal := by
    rw [hkl_avg, intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  have hI_avg : (∫ t in Ioo 0 T, I_at t) / T = I_v_T := by
    dsimp only [I_v_T]; rw [hvel.2.2.2.2.1]
  have hfor_all_W : ∀ W : Z → V, Admissible W → Action W < ⊤ →
      (klDiv (τ ⊗ₘ κ) (τ.prod μ)).toReal ≤
        ((3 + 7 * C_cut) / α ^ 2) *
          (max 1 (1 / (ρ_T2 * T ^ 2)) * I_v_T + ρ_T2⁻¹ * (Action W).toReal) := by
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
    have hmainW := (hcompW.2.2 μ_X_pm hσ2 hσ_ent).2 T_opt hT_meas hT_push hT_opt
    have hCtrl_bd := abs_ctrl_le_sqrt_transportCost_mul_action T hT U hZ ν g hg0 hmass hν
      hcompW.1.1 W hW_adm.1 hW_ctrl μ_X_pm hσ2 T_opt hT_meas hT_push hT_opt hmainW.1
      hmainW.2.2.2.2.2.2.2.1.2.2.2
    let J_at : ℝ → ℝ := fun t =>
      (∫⁻ z : P, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (g (projIcc 0 T hT.le t) z) ∂μ).toReal
    have hJ_int_0T : IntegrableOn J_at (Ioo 0 T) volume := hCtrl_bd.2.2.1
    have hJ_avg : (∫ t in Ioo 0 T, J_at t) / T = (Action W).toReal := by
      rw [hCtrl_bd.2.2.2.1]
      dsimp only [Action]
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hT.le, inv_mul_eq_div]
    have hwin (k : ℕ) (hk : k ∈ Finset.range N) :
        ∫ t in Ioo ((k : ℝ) * L) (((k + 1 : ℕ) : ℝ) * L), H_tot_ext t ≤
          ((3 + 7 * C_cut) / α ^ 2) *
            (max 1 (1 / (ρ_T2 * L ^ 2)) * (∫ t in Ioo ((k : ℝ) * L) (((k + 1 : ℕ) : ℝ) * L), I_at t) +
              ρ_T2⁻¹ * (∫ t in Ioo ((k : ℝ) * L) (((k + 1 : ℕ) : ℝ) * L), J_at t)) := by
      have hk_lt : k < N := Finset.mem_range.mp hk
      have ha : 0 ≤ (k : ℝ) * L := mul_nonneg (Nat.cast_nonneg k) hL_pos.le
      have hab : (k : ℝ) * L < ((k + 1 : ℕ) : ℝ) * L := by
        have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
        exact mul_lt_mul_of_pos_right hlt hL_pos
      have hb : ((k + 1 : ℕ) : ℝ) * L ≤ T := by
        have hle_N : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk_lt)
        have h1 := mul_le_mul_of_nonneg_right hle_N hL_pos.le
        have hNL : (N : ℝ) * L = T := by
          dsimp only [L]; field_simp [(Nat.cast_pos.mpr hN_pos).ne']
        linarith [h1, hNL]
      have hlen : ((k + 1 : ℕ) : ℝ) * L - (k : ℝ) * L = L := by push_cast; ring
      have hsub := window_lsi_of_length_lt hC_pos hχ_rescale hT U hU hZ hK hHessian hρ_T2 hT2 hα
        ν g hg0 hmass hν hμ2 hinitial2 hinitialEntropy hFisher W hW_adm.1 hW_ctrl
        ⟨hW_adm.2.1, hW_adm.2.2⟩ T_opt hT_meas hT_push hT_opt ha hab hb (hlen.symm ▸ hL_lt)
      simpa only [hlen] using hsub
    have hsum_le :
        (∑ k ∈ Finset.range N, ∫ t in Ioo ((k : ℝ) * L) (((k + 1 : ℕ) : ℝ) * L), H_tot_ext t) ≤
          ((3 + 7 * C_cut) / α ^ 2) *
            (max 1 (1 / (ρ_T2 * L ^ 2)) *
                (∑ k ∈ Finset.range N, ∫ t in Ioo ((k : ℝ) * L) (((k + 1 : ℕ) : ℝ) * L), I_at t) +
              ρ_T2⁻¹ *
                (∑ k ∈ Finset.range N, ∫ t in Ioo ((k : ℝ) * L) (((k + 1 : ℕ) : ℝ) * L), J_at t)) := by
      have h1 := Finset.sum_le_sum hwin
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
      exact h1
    have hadj (F : ℝ → ℝ) (hF : IntegrableOn F (Ioo 0 T) volume) :
        (∑ k ∈ Finset.range N, ∫ t in Ioo ((k : ℝ) * L) (((k + 1 : ℕ) : ℝ) * L), F t) =
          ∫ t in Ioo 0 T, F t := by
      have hII_0T : IntervalIntegrable F volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hF
      have hstep (k : ℕ) (hk : k < N) :
          (∫ t in Ioo ((k : ℝ) * L) (((k + 1 : ℕ) : ℝ) * L), F t) =
            ∫ t in ((k : ℝ) * L)..(((k + 1 : ℕ) : ℝ) * L), F t := by
        have hle : (k : ℝ) * L ≤ ((k + 1 : ℕ) : ℝ) * L := by
          have hlt : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
          exact mul_le_mul_of_nonneg_right hlt hL_pos.le
        rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
      rw [Finset.sum_congr rfl fun k hk => hstep k (Finset.mem_range.mp hk)]
      have hint_k (k : ℕ) (hk : k < N) :
          IntervalIntegrable F volume ((k : ℝ) * L) (((k + 1 : ℕ) : ℝ) * L) := by
        have ha : 0 ≤ (k : ℝ) * L := mul_nonneg (Nat.cast_nonneg k) hL_pos.le
        have hle : (k : ℝ) * L ≤ ((k + 1 : ℕ) : ℝ) * L := by
          have hlt : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
          exact mul_le_mul_of_nonneg_right hlt hL_pos.le
        have hb : ((k + 1 : ℕ) : ℝ) * L ≤ T := by
          have hle_N : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
          have h1 := mul_le_mul_of_nonneg_right hle_N hL_pos.le
          have hNL : (N : ℝ) * L = T := by
            dsimp only [L]; field_simp [(Nat.cast_pos.mpr hN_pos).ne']
          linarith [h1, hNL]
        exact hII_0T.mono_set (by simpa only [uIcc_of_le hT.le, uIcc_of_le hle] using Icc_subset_Icc ha hb)
      have htot := intervalIntegral.sum_integral_adjacent_intervals hint_k
      have hNL : (N : ℝ) * L = T := by
        dsimp only [L]; field_simp [(Nat.cast_pos.mpr hN_pos).ne']
      rw [Nat.cast_zero, zero_mul, hNL, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo] at htot
      exact htot
    rw [hadj H_tot_ext hHtot_int_0T, hadj I_at hI_int_0T, hadj J_at hJ_int_0T] at hsum_le
    have hdiv := div_le_div_of_nonneg_right hsum_le hT.le
    have hrhs_eq : ((3 + 7 * C_cut) / α ^ 2) *
          (max 1 (1 / (ρ_T2 * L ^ 2)) * (∫ t in Ioo 0 T, I_at t) +
            ρ_T2⁻¹ * (∫ t in Ioo 0 T, J_at t)) / T =
        ((3 + 7 * C_cut) / α ^ 2) *
          (max 1 (1 / (ρ_T2 * T ^ 2)) * ((∫ t in Ioo 0 T, I_at t) / T) +
            ρ_T2⁻¹ * ((∫ t in Ioo 0 T, J_at t) / T)) := by
      rw [hmax_coef]; ring
    rw [htot_avg, hrhs_eq, hI_avg, hJ_avg] at hdiv
    exact hdiv
  have hinf := le_of_forall_admissible_control_le (P_adm := Admissible) (J := Action)
    (F := fun a : ℝ => ((3 + 7 * C_cut) / α ^ 2) * (max 1 (1 / (ρ_T2 * T ^ 2)) * I_v_T + ρ_T2⁻¹ * a))
    ⟨W₀, hW₀_adm, hW₀_act⟩
    (fun a _ b _ hab => by
      have hc1 : 0 ≤ (3 + 7 * C_cut) / α ^ 2 := by positivity
      have hc2 : 0 ≤ ρ_T2⁻¹ := by positivity
      dsimp only
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hab hc2)) hc1)
    (by fun_prop)
    hfor_all_W
  exact ⟨hkl_lt, hinf.1, hinf.2⟩

end SpaceTimeHWI.Kinetic

end
