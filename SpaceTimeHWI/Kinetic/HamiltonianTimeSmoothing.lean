/-
Hamiltonian extension and time smoothing for compactly supported controlled curves (Theorem A.7 Step 3).
-/
module

public import SpaceTimeHWI.Analysis.ConvolutionL1
public import SpaceTimeHWI.Analysis.HamiltonianIntegration
public import SpaceTimeHWI.Analysis.WeightedActionSmoothing
public import SpaceTimeHWI.Kinetic.CompactConvolution
public import SpaceTimeHWI.Kinetic.CurrentConvolution
public import SpaceTimeHWI.Kinetic.GalileanCompactSmoothing
public import SpaceTimeHWI.Kinetic.MovingTestEndpoints
public import SpaceTimeHWI.Kinetic.SmoothFlowLaw
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hamiltonian extension and space-time smoothing of compact controlled curves

Step 3 of Theorem A.7 (`thm:recovery` in `arXiv:2611.04831v2`, lines 1850–1899):
starting from a compactly supported Galilean-smoothed curve `(ν_ε, ρ_ε, F_ε)`
on `[0, T]` with phase regularity `ContDiff ℝ ∞` at each fixed time, extend
`ρ_ε` past `t = 0` and `t = T` to `(-δ₀, T + δ₀)` along the globally Lipschitz
truncated Hamiltonian flow `(v, -∇U_trunc(x))` while extending `F_ε` by `0`
outside `(0, T)`.

Unit mass along the flow is proved by `HamiltonianIntegration` (differentiating
`∫ g(Φ(-t, z)) dz` via the group identity without any Liouville Jacobian), and
the moving-test endpoint identity cancels boundary terms at `0` and `T` to yield
`HasWeakDivergenceZero` on `(-δ₀, T + δ₀) × P`.

Time mollification `ζ_δ *_t (ρ_ext, F_ext)` then yields jointly `ContDiff ℝ ∞`
space-time `(ρ_δ, F_δ)` with uniform compact support, weak continuity equation,
uniform `W₂` convergence, weighted `L¹` and current `L¹` convergence, action
convergence, and uniform total/marginal entropy convergence as `δ → 0⁺`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace Topology
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Transport
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open scoped ENNReal NNReal ContDiff Convolution Distributions BoundedContinuousFunction RealInnerProductSpace

namespace SpaceTimeHWI.Kinetic

section VolumeInstances

local instance timeSmoothingPhaseVolume_isAddHaarMeasure {d : ℕ} :
    (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

local instance timeSmoothingPhaseVolume_isNegInvariant {d : ℕ} :
    (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).IsNegInvariant where
  neg_eq_self := by
    change Measure.map (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      (-z.1, -z.2)) volume = volume
    simpa [Measure.volume_eq_prod, Prod.map_def] using
      (((volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_neg).prod
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_neg)).map_eq

local instance timeSmoothingRealVolume_isNegInvariant :
    (volume : Measure ℝ).IsNegInvariant where
  neg_eq_self := by
    change Measure.map (fun t : ℝ => -t) volume = volume
    exact (LinearIsometryEquiv.neg ℝ (E := ℝ)).measurePreserving.map_eq

end VolumeInstances

section TimeKernelAndParametricSmoothness

private theorem restrict_Ioo_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (volume : Measure ℝ).restrict (Ioo a c) =
      volume.restrict (Ioo a b) + volume.restrict (Ioo b c) := by
  simp_rw [restrict_Ioo_eq_restrict_Ioc]
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc,
    Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]

/-- Standard 1D even, smooth, compactly supported, unit-mass time mollifier
supported in `Metric.closedBall 0 1`. -/
@[expose] noncomputable def compactRecoveryTimeKernel : ℝ → ℝ :=
  fun s =>
    let k := ContDiffBump.normed (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) volume
    (k (-s) + k s) / 2

private theorem compactRecoveryTimeKernel_props :
    let ζ := compactRecoveryTimeKernel
    ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ (∀ s, 0 ≤ ζ s) ∧
      (∫ s, ζ s) = 1 ∧ (∀ s, ζ (-s) = ζ s) ∧
      (∀ s ∈ Function.support ζ, |s| ≤ 1) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let k : ℝ → ℝ := b.normed volume
  let ζ := compactRecoveryTimeKernel
  have hk_sm : ContDiff ℝ ∞ k := b.contDiff_normed
  have hsm : ContDiff ℝ ∞ ζ :=
    ((hk_sm.comp contDiff_neg).add hk_sm).div_const 2
  have hk_supp_sub : Function.support k ⊆ Metric.ball (0 : ℝ) 1 := by
    intro s hs
    by_contra hn
    have h0 : b s = 0 := Function.notMem_support.mp (by rwa [b.support_eq])
    exact hs (by simp [k, ContDiffBump.normed_def, h0])
  have hsupp_sub : Function.support ζ ⊆ Metric.ball (0 : ℝ) 1 := by
    intro s hs
    by_contra hn
    have hn' : -s ∉ Metric.ball (0 : ℝ) 1 := fun hm => hn (by simpa [Metric.mem_ball, dist_zero_right] using hm)
    have h1 : k s = 0 := Function.notMem_support.mp fun hm => hn (hk_supp_sub hm)
    have h2 : k (-s) = 0 := Function.notMem_support.mp fun hm => hn' (hk_supp_sub hm)
    exact hs (by change (k (-s) + k s) / 2 = 0; rw [h1, h2]; norm_num)
  have hc : HasCompactSupport ζ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) 1)
      fun s hs => Metric.ball_subset_closedBall (hsupp_sub hs)
  have hcpos : 0 < ∫ t : ℝ, (b t : ℝ) := b.integral_pos (μ := volume)
  have hk_nn (s : ℝ) : 0 ≤ k s := by
    simpa [k, ContDiffBump.normed_def] using div_nonneg (b.nonneg' s) hcpos.le
  have hnn (s : ℝ) : 0 ≤ ζ s :=
    div_nonneg (add_nonneg (hk_nn (-s)) (hk_nn s)) (by norm_num)
  have hk_i : Integrable k volume :=
    hk_sm.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) 1)
        fun s hs => Metric.ball_subset_closedBall (hk_supp_sub hs))
  have hk_mass : (∫ s, k s) = 1 := b.integral_normed
  have hmass : (∫ s, ζ s) = 1 := by
    change (∫ s, (k (-s) + k s) / 2) = 1
    rw [integral_div, integral_add hk_i.comp_neg hk_i, integral_neg_eq_self, hk_mass]
    norm_num
  have heven (s : ℝ) : ζ (-s) = ζ s := by
    change (k (- -s) + k (-s)) / 2 = (k (-s) + k s) / 2
    rw [neg_neg, add_comm]
  have hbnd (s : ℝ) (hs : s ∈ Function.support ζ) : |s| ≤ 1 := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using
      Metric.ball_subset_closedBall (hsupp_sub hs)
  exact ⟨hsm, hc, hnn, hmass, heven, hbnd⟩

/-- Rescaled 1D time mollifier `ζ_δ(s) = δ⁻¹ * ζ(δ⁻¹ * s)`. -/
@[expose] noncomputable def scaledTimeKernel (ζ : ℝ → ℝ) (δ s : ℝ) : ℝ :=
  δ⁻¹ * ζ (δ⁻¹ * s)

private theorem scaledTimeKernel_props {ζ : ℝ → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (_hcζ : HasCompactSupport ζ) (hζ0 : ∀ s, 0 ≤ ζ s)
    (hmass : (∫ s, ζ s) = 1) (hζeven : ∀ s, ζ (-s) = ζ s)
    (hζsupp : ∀ s ∈ Function.support ζ, |s| ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (scaledTimeKernel ζ δ) ∧ HasCompactSupport (scaledTimeKernel ζ δ) ∧
      (∀ s, 0 ≤ scaledTimeKernel ζ δ s) ∧ (∫ s, scaledTimeKernel ζ δ s) = 1 ∧
      (∀ s, scaledTimeKernel ζ δ (-s) = scaledTimeKernel ζ δ s) ∧
      (∀ s ∈ Function.support (scaledTimeKernel ζ δ), |s| ≤ δ) := by
  have hsm : ContDiff ℝ ∞ (scaledTimeKernel ζ δ) :=
    contDiff_const.mul (hζ.comp (contDiff_const.mul contDiff_id))
  have hsupp : ∀ s ∈ Function.support (scaledTimeKernel ζ δ), |s| ≤ δ := by
    intro s hs
    have hnz : δ⁻¹ * s ∈ Function.support ζ := fun h0 => hs (by
      change δ⁻¹ * ζ (δ⁻¹ * s) = 0
      rw [h0, mul_zero])
    have hb := hζsupp (δ⁻¹ * s) hnz
    rw [abs_mul, abs_inv, abs_of_pos hδ, inv_mul_le_iff₀ hδ, mul_one] at hb
    exact hb
  have hc : HasCompactSupport (scaledTimeKernel ζ δ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) δ)
      fun s hs => by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        exact hsupp s hs
  have hnn (s : ℝ) : 0 ≤ scaledTimeKernel ζ δ s :=
    mul_nonneg (inv_nonneg.mpr hδ.le) (hζ0 _)
  have hint : (∫ s, scaledTimeKernel ζ δ s) = 1 := by
    change (∫ s, δ⁻¹ * ζ (δ⁻¹ • s)) = 1
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume ζ hδ.le,
      hmass, Module.finrank_self, pow_one, smul_eq_mul, mul_one, inv_mul_cancel₀ hδ.ne']
  have heven (s : ℝ) : scaledTimeKernel ζ δ (-s) = scaledTimeKernel ζ δ s := by
    change δ⁻¹ * ζ (δ⁻¹ * (-s)) = δ⁻¹ * ζ (δ⁻¹ * s)
    rw [mul_neg, hζeven]
  exact ⟨hsm, hc, hnn, hint, heven, hsupp⟩

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

private theorem euclideanSpace_sum_single (v : V) :
    (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
  ext j
  simp [Pi.single_apply]

/-- Smoothness in `(t, z)` of time-mollified Galilean spatial averages against
an `L¹` vector field on `(0, T) × B_R`, proved by finite basis decomposition and
Mathlib's `ContDiff.parametric_integral`. -/
private theorem contDiff_galilean_time_mollify_field
    {T R : ℝ} (_hT : 0 ≤ T) (_hR : 0 ≤ R)
    {k_t : ℝ → ℝ} (hkt : ContDiff ℝ ∞ k_t)
    {k_p : P → ℝ} (hkp : ContDiff ℝ ∞ k_p)
    {G : Z → V}
    (hG_i : Integrable G (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume))
    (hG_supp : ∀ p : Z, p.2 ∉ Metric.closedBall (0 : P) R → G p = 0) :
    ContDiff ℝ ∞ (fun p : Z =>
      ∫ τ in Ioo 0 T, k_t (p.1 - τ) •
        ∫ y in Metric.closedBall (0 : P) R,
          k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) • G (τ, y)) := by
  let μ_st : Measure Z := ((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume
  let S₀ : Set Z := Ioo 0 T ×ˢ Metric.closedBall (0 : P) R
  let K₀ : Set Z := Icc 0 T ×ˢ Metric.closedBall (0 : P) R
  have hK₀ : IsCompact K₀ := isCompact_Icc.prod (isCompact_closedBall (0 : P) R)
  have hS₀_sub : S₀ ⊆ K₀ := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  let Φ : Z → Z → ℝ := fun p q =>
    k_t (p.1 - q.1) * k_p (p.2.1 - q.2.1 - q.1 • (p.2.2 - q.2.2), p.2.2 - q.2.2)
  have hΦ_sm : ContDiff ℝ ∞ Φ.uncurry := by
    have ht' : ContDiff ℝ ∞ (fun x : Z × Z => k_t (x.1.1 - x.2.1)) :=
      hkt.comp (contDiff_fst.fst.sub contDiff_snd.fst)
    have hp1 : ContDiff ℝ ∞ (fun x : Z × Z =>
        (x.1.2.1 - x.2.2.1) - x.2.1 • (x.1.2.2 - x.2.2.2)) :=
      (contDiff_fst.snd.fst.sub contDiff_snd.snd.fst).sub
        (contDiff_snd.fst.smul (contDiff_fst.snd.snd.sub contDiff_snd.snd.snd))
    have hp2 : ContDiff ℝ ∞ (fun x : Z × Z => x.1.2.2 - x.2.2.2) :=
      contDiff_fst.snd.snd.sub contDiff_snd.snd.snd
    exact ht'.mul (hkp.comp (hp1.prodMk hp2))
  let e : Fin d → V := fun i => EuclideanSpace.single i (1 : ℝ)
  let c_pos : Fin d → Z → ℝ := fun i q => max ((G q) i) 0
  let c_neg : Fin d → Z → ℝ := fun i q => max (-((G q) i)) 0
  have hc_int (i : Fin d) : Integrable (c_pos i) μ_st ∧ Integrable (c_neg i) μ_st := by
    have hcomp_m : AEStronglyMeasurable (fun q : Z => (G q) i) μ_st :=
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).aestronglyMeasurable.comp_aemeasurable
        hG_i.aestronglyMeasurable.aemeasurable
    have hcomp_i : Integrable (fun q : Z => (G q) i) μ_st :=
      (hG_i.norm).mono' hcomp_m (Eventually.of_forall fun q => by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (G q) i)
    exact ⟨hcomp_i.pos_part, hcomp_i.neg_part⟩
  let μ_pos (i : Fin d) : Measure Z := μ_st.withDensity (fun q => ENNReal.ofReal (c_pos i q))
  let μ_neg (i : Fin d) : Measure Z := μ_st.withDensity (fun q => ENNReal.ofReal (c_neg i q))
  have hμ_fin (i : Fin d) : μ_pos i S₀ ≠ ⊤ ∧ μ_neg i S₀ ≠ ⊤ := by
    have hm1 := ((hc_int i).1.norm).lintegral_lt_top
    have hm2 := ((hc_int i).2.norm).lintegral_lt_top
    have hpos_le : μ_pos i S₀ ≤ ∫⁻ q, ENNReal.ofReal ‖c_pos i q‖ ∂μ_st := by
      rw [withDensity_apply _ (measurableSet_Ioo.prod Metric.isClosed_closedBall.measurableSet)]
      refine (setLIntegral_le_lintegral _ _).trans_eq (lintegral_congr fun q => ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _)]
    have hneg_le : μ_neg i S₀ ≤ ∫⁻ q, ENNReal.ofReal ‖c_neg i q‖ ∂μ_st := by
      rw [withDensity_apply _ (measurableSet_Ioo.prod Metric.isClosed_closedBall.measurableSet)]
      refine (setLIntegral_le_lintegral _ _).trans_eq (lintegral_congr fun q => ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact ⟨(hpos_le.trans_lt hm1).ne, (hneg_le.trans_lt hm2).ne⟩
  have hI_pos (i : Fin d) : ContDiff ℝ ∞ (fun p : Z => ∫ q in S₀, Φ p q ∂μ_pos i) :=
    hΦ_sm.parametric_integral hK₀ hS₀_sub (hμ_fin i).1
  have hI_neg (i : Fin d) : ContDiff ℝ ∞ (fun p : Z => ∫ q in S₀, Φ p q ∂μ_neg i) :=
    hΦ_sm.parametric_integral hK₀ hS₀_sub (hμ_fin i).2
  have h_sum_sm : ContDiff ℝ ∞ (fun p : Z =>
      ∑ i : Fin d, ((∫ q in S₀, Φ p q ∂μ_pos i) - (∫ q in S₀, Φ p q ∂μ_neg i)) • e i) :=
    ContDiff.sum fun i _ => ((hI_pos i).sub (hI_neg i)).smul contDiff_const
  suffices h_eq : (fun p : Z =>
      ∫ τ in Ioo 0 T, k_t (p.1 - τ) •
        ∫ y in Metric.closedBall (0 : P) R,
          k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) • G (τ, y)) =
      (fun p : Z => ∑ i : Fin d,
        ((∫ q in S₀, Φ p q ∂μ_pos i) - (∫ q in S₀, Φ p q ∂μ_neg i)) • e i) by
    rw [h_eq]; exact h_sum_sm
  funext p; symm
  have hΦ_bdd : ∃ M : ℝ, ∀ q ∈ S₀, ‖Φ p q‖ ≤ M := by
    obtain ⟨M, hM⟩ := hK₀.bddAbove_image
      ((hΦ_sm.continuous.comp (continuous_const.prodMk continuous_id)).norm.continuousOn)
    exact ⟨M, fun q hq => hM ⟨q, hS₀_sub hq, rfl⟩⟩
  obtain ⟨M, hM⟩ := hΦ_bdd
  have hΦ_cont_q : Continuous (fun q : Z => Φ p q) :=
    hΦ_sm.continuous.comp (continuous_const.prodMk continuous_id)
  have h_int_full : IntegrableOn (fun q : Z => Φ p q • G q) S₀ μ_st := by
    refine (hG_i.integrableOn.norm.const_mul (max M 0)).mono' ?_ ?_
    · exact (hΦ_cont_q.aestronglyMeasurable.restrict).smul hG_i.aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod Metric.isClosed_closedBall.measurableSet)]
        with q hq
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((hM q hq).trans (le_max_left _ _)) le_rfl (norm_nonneg _) (le_max_right _ _)
  have h_prod_st : Integrable (fun q : Z => Φ p q • G q) μ_st := by
    refine h_int_full.integrable_of_ae_notMem_eq_zero ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
      with q hqt hnot
    have hny : q.2 ∉ Metric.closedBall (0 : P) R := fun hy => hnot ⟨hqt, hy⟩
    rw [hG_supp q hny, smul_zero]
  have h_fub : (∫ τ in Ioo 0 T, k_t (p.1 - τ) •
      ∫ y in Metric.closedBall (0 : P) R,
        k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) • G (τ, y)) =
      ∫ q in S₀, Φ p q • G q ∂μ_st := by
    have h_inner_eq (τ : ℝ) (hτ : τ ∈ Ioo 0 T) :
        k_t (p.1 - τ) • (∫ y in Metric.closedBall (0 : P) R,
          k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) • G (τ, y)) =
        ∫ y, Φ p (τ, y) • G (τ, y) := by
      have heq_y : (∫ y in Metric.closedBall (0 : P) R,
          k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) • G (τ, y)) =
          ∫ y, k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) • G (τ, y) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
        rw [hG_supp (τ, y) hy, smul_zero]
      rw [heq_y, ← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [Φ, smul_smul]
    have h_st_eq : (∫ q in S₀, Φ p q • G q ∂μ_st) = ∫ q : Z, Φ p q • G q ∂μ_st := by
      refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
        with q hqt hq
      have hny : q.2 ∉ Metric.closedBall (0 : P) R := fun hy => hq ⟨hqt, hy⟩
      rw [hG_supp q hny, smul_zero]
    rw [h_st_eq, integral_prod _ h_prod_st]
    change _ = ∫ τ in Ioo 0 T, ∫ y, Φ p (τ, y) • G (τ, y)
    rw [← setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun τ hτ => h_inner_eq τ hτ)]
  rw [h_fub]
  have h_decomp_int : (∫ q in S₀, Φ p q • G q ∂μ_st) =
      ∑ i : Fin d, ∫ q in S₀, (Φ p q * (c_pos i q - c_neg i q)) • e i ∂μ_st := by
    have h_eq (q : Z) : Φ p q • G q = ∑ i : Fin d, (Φ p q * (c_pos i q - c_neg i q)) • e i := by
      have hsub (i : Fin d) : c_pos i q - c_neg i q = (G q) i := by
        simp only [c_pos, c_neg]; linarith [max_zero_sub_max_neg_zero_eq_self ((G q) i)]
      conv_lhs => rw [← euclideanSpace_sum_single (G q), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, hsub i]
    rw [setIntegral_congr_ae (measurableSet_Ioo.prod Metric.isClosed_closedBall.measurableSet)
      (Eventually.of_forall fun q _ => h_eq q)]
    refine integral_finsetSum _ fun i _ => ?_
    have hi_c : IntegrableOn (fun q : Z => Φ p q * (c_pos i q - c_neg i q)) S₀ μ_st := by
      refine (((hc_int i).1.sub (hc_int i).2).integrableOn.norm.const_mul (max M 0)).mono' ?_ ?_
      · exact (hΦ_cont_q.aestronglyMeasurable.restrict).mul
          (((hc_int i).1.sub (hc_int i).2).aestronglyMeasurable.restrict)
      · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod Metric.isClosed_closedBall.measurableSet)]
          with q hq
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul ((hM q hq).trans (le_max_left _ _)) le_rfl (norm_nonneg _) (le_max_right _ _)
    exact hi_c.smul_const (e i)
  rw [h_decomp_int]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_const]
  congr 1
  have hmS₀ : MeasurableSet S₀ := measurableSet_Ioo.prod Metric.isClosed_closedBall.measurableSet
  have hpos_eq : (∫ q in S₀, Φ p q * c_pos i q ∂μ_st) = ∫ q in S₀, Φ p q ∂μ_pos i := by
    dsimp only [μ_pos]
    rw [restrict_withDensity hmS₀,
      integral_withDensity_eq_integral_toReal_smul₀
        ((hc_int i).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul, mul_comm]
  have hneg_eq : (∫ q in S₀, Φ p q * c_neg i q ∂μ_st) = ∫ q in S₀, Φ p q ∂μ_neg i := by
    dsimp only [μ_neg]
    rw [restrict_withDensity hmS₀,
      integral_withDensity_eq_integral_toReal_smul₀
        ((hc_int i).2.aestronglyMeasurable.aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul, mul_comm]
  have hi_pos : IntegrableOn (fun q : Z => Φ p q * c_pos i q) S₀ μ_st := by
    refine ((hc_int i).1.integrableOn.norm.const_mul (max M 0)).mono' ?_ ?_
    · exact (hΦ_cont_q.aestronglyMeasurable.restrict).mul (hc_int i).1.aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem hmS₀] with q hq
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul ((hM q hq).trans (le_max_left _ _)) le_rfl (norm_nonneg _) (le_max_right _ _)
  have hi_neg : IntegrableOn (fun q : Z => Φ p q * c_neg i q) S₀ μ_st := by
    refine ((hc_int i).2.integrableOn.norm.const_mul (max M 0)).mono' ?_ ?_
    · exact (hΦ_cont_q.aestronglyMeasurable.restrict).mul (hc_int i).2.aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem hmS₀] with q hq
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul ((hM q hq).trans (le_max_left _ _)) le_rfl (norm_nonneg _) (le_max_right _ _)
  rw [← hpos_eq, ← hneg_eq, ← integral_sub hi_pos hi_neg]
  refine setIntegral_congr_ae hmS₀ (Eventually.of_forall fun q _ => ?_)
  ring

/-- Smoothness in `(t, z)` of the interior `[0, T]` time-mollified Galilean density
via `ContDiff.parametric_integral` against the finite `occupationMeasure`. -/
private theorem contDiff_galilean_time_mollify_density
    {T R : ℝ} (hT : 0 ≤ T) (_hR : 0 ≤ R)
    (νR : C(Icc 0 T, ProbabilityMeasure P))
    (hνR_supp : ∀ t : Icc 0 T, (νR t : Measure P) (Metric.closedBall (0 : P) R)ᶜ = 0)
    {k_t : ℝ → ℝ} (hkt : ContDiff ℝ ∞ k_t)
    {k_p : P → ℝ} (hkp : ContDiff ℝ ∞ k_p) :
    ContDiff ℝ ∞ (fun p : Z =>
      ∫ τ in Ioo 0 T, k_t (p.1 - τ) *
        ∫ y, k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2)
          ∂(probabilityCurveKernel hT νR τ)) := by
  let η : Measure Z := occupationMeasure hT νR
  let S₀ : Set Z := Icc 0 T ×ˢ Metric.closedBall (0 : P) R
  have hK₀ : IsCompact S₀ := isCompact_Icc.prod (isCompact_closedBall (0 : P) R)
  have hη_fin : η S₀ ≠ ⊤ := measure_ne_top η S₀
  let Φ : Z → Z → ℝ := fun p q =>
    k_t (p.1 - q.1) * k_p (p.2.1 - q.2.1 - q.1 • (p.2.2 - q.2.2), p.2.2 - q.2.2)
  have hΦ_sm : ContDiff ℝ ∞ Φ.uncurry := by
    have ht' : ContDiff ℝ ∞ (fun x : Z × Z => k_t (x.1.1 - x.2.1)) :=
      hkt.comp (contDiff_fst.fst.sub contDiff_snd.fst)
    have hp1 : ContDiff ℝ ∞ (fun x : Z × Z =>
        (x.1.2.1 - x.2.2.1) - x.2.1 • (x.1.2.2 - x.2.2.2)) :=
      (contDiff_fst.snd.fst.sub contDiff_snd.snd.fst).sub
        (contDiff_snd.fst.smul (contDiff_fst.snd.snd.sub contDiff_snd.snd.snd))
    have hp2 : ContDiff ℝ ∞ (fun x : Z × Z => x.1.2.2 - x.2.2.2) :=
      contDiff_fst.snd.snd.sub contDiff_snd.snd.snd
    exact ht'.mul (hkp.comp (hp1.prodMk hp2))
  have h_sm := hΦ_sm.parametric_integral hK₀ Subset.rfl hη_fin (μ := η)
  suffices h_eq : (fun p : Z =>
      ∫ τ in Ioo 0 T, k_t (p.1 - τ) *
        ∫ y, k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2)
          ∂(probabilityCurveKernel hT νR τ)) =
      (fun p : Z => ∫ q in S₀, Φ p q ∂η) by
    rw [h_eq]; exact h_sm
  funext p; symm
  have h_conc : η S₀ᶜ = 0 := occupationMeasure_compact_concentration hT νR
    (isCompact_closedBall (0 : P) R) hνR_supp
  have h_ae : ∀ᵐ q ∂η, q ∈ S₀ := ae_iff.mpr h_conc
  have h_set_eq : (∫ q in S₀, Φ p q ∂η) = ∫ q, Φ p q ∂η :=
    setIntegral_eq_integral_of_ae_compl_eq_zero (h_ae.mono fun _ hq hnot => (hnot hq).elim)
  rw [h_set_eq]
  have hΦ_int : Integrable (fun q : Z => Φ p q) η := by
    have hm : AEStronglyMeasurable (fun q : Z => Φ p q) η :=
      (hΦ_sm.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    obtain ⟨M, hM⟩ := hK₀.bddAbove_image
      ((hΦ_sm.continuous.comp (continuous_const.prodMk continuous_id)).norm.continuousOn)
    refine ((integrable_const (max M 0)).mono' hm ?_)
    filter_upwards [h_ae] with q hq
    exact (hM ⟨q, hq, rfl⟩).trans (le_max_left _ _)
  rw [integral_occupationMeasure hT νR hΦ_int]
  refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun τ _ => ?_)
  have h_inner_eq : (∫ y, Φ p (τ, y) ∂(probabilityCurveKernel hT νR τ)) =
      k_t (p.1 - τ) * ∫ y, k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2)
        ∂(probabilityCurveKernel hT νR τ) := by
    rw [← integral_const_mul]
  exact h_inner_eq

end TimeKernelAndParametricSmoothness

section HamiltonianExtension

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- Truncated Hamiltonian flow and exact transport identities (with unit-mass
preservation proved via `HamiltonianIntegration`, without Liouville theorem). -/
private theorem truncated_hamiltonian_flow_confinement
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (R₁ : ℝ) (hR₁ : 0 ≤ R₁) :
    let R₂ : ℝ := R₁ + 1
    let b_V : ContDiffBump (0 : V) :=
      ⟨R₁ + 3, R₁ + 4, by linarith, by linarith⟩
    let U_trunc : V → ℝ := fun x => b_V x * U x
    let A : V → V := fun x => -(gradient U_trunc x)
    let b : P → P := fun z => (z.2, A z.1)
    ∃ (δ₀ : ℝ) (Φ : ℝ × P → P),
      0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
      ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      ContDiff ℝ ∞ Φ ∧
      (∀ z, Φ (0, z) = z) ∧
      (∀ t z, HasDerivAt (fun s => Φ (s, z)) (b (Φ (t, z))) t) ∧
      (∀ s t z, Φ (s + t, z) = Φ (s, Φ (t, z))) ∧
      (∀ x ∈ Metric.closedBall (0 : V) (R₂ + 1), A x = -(gradient U x)) ∧
      (∀ s ∈ Icc (-δ₀) δ₀, ∀ y ∈ Metric.closedBall (0 : P) R₁,
        Φ (s, y) ∈ Metric.closedBall (0 : P) R₂) ∧
      (∀ s ∈ Icc (-δ₀) δ₀, ∀ z ∉ Metric.closedBall (0 : P) R₂,
        Φ (-s, z) ∉ Metric.closedBall (0 : P) R₁) := by
  intro R₂ b_V U_trunc A b
  have hU_trunc : ContDiff ℝ ∞ U_trunc := b_V.contDiff.mul hU
  have hU_trunc_supp : HasCompactSupport U_trunc :=
    b_V.hasCompactSupport.mul_right
  have hA_sm : ContDiff ℝ ∞ A := (contDiff_gradient_of_smooth hU_trunc).neg
  have hA_supp : HasCompactSupport A := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) (R₁ + 4))
      fun x hx => ?_
    by_contra hnot
    have hev : U_trunc =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      have hopen : IsOpen (Metric.closedBall (0 : V) (R₁ + 4))ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl
      refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hnot) fun y hy => ?_
      have hynot : y ∉ Metric.ball (0 : V) (R₁ + 4) := fun hm => hy (Metric.ball_subset_closedBall hm)
      have hb0 : b_V y = 0 := Function.notMem_support.mp (by rwa [b_V.support_eq])
      simp [U_trunc, hb0]
    have hgrad0 : gradient U_trunc x = 0 := by
      simp only [gradient]
      rw [hev.fderiv_eq, fderiv_const_apply]
      simp
    exact hx (by simp [A, hgrad0])
  have hA_eq : ∀ x ∈ Metric.closedBall (0 : V) (R₂ + 1), A x = -(gradient U x) := by
    intro x hx
    have hball : x ∈ Metric.ball (0 : V) (R₁ + 3) := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      dsimp [R₂] at hx
      linarith
    have hev : U_trunc =ᶠ[𝓝 x] U := by
      refine Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hball) fun y hy => ?_
      have hb1 : b_V y = 1 := b_V.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      simp [U_trunc, hb1]
    have hgrad : gradient U_trunc x = gradient U x := by
      simp only [gradient]
      rw [Filter.EventuallyEq.fderiv_eq hev]
    simp [A, hgrad]
  obtain ⟨L_A, hLA⟩ := hA_sm.lipschitzWith_of_hasCompactSupport hA_supp (by simp)
  let L_b : ℝ≥0 := max 1 L_A
  have hb_sm : ContDiff ℝ ∞ b := contDiff_snd.prodMk (hA_sm.comp contDiff_fst)
  have hb_lip : LipschitzWith L_b b := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    rw [Prod.dist_eq, max_le_iff]
    constructor
    · calc
        dist z₁.2 z₂.2 ≤ max (dist z₁.1 z₂.1) (dist z₁.2 z₂.2) := le_max_right _ _
        _ = dist z₁ z₂ := Prod.dist_eq.symm
        _ = (1 : ℝ) * dist z₁ z₂ := (one_mul _).symm
        _ ≤ (L_b : ℝ) * dist z₁ z₂ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast le_max_left (1 : ℝ≥0) L_A) dist_nonneg
    · calc
        dist (A z₁.1) (A z₂.1) ≤ (L_A : ℝ) * dist z₁.1 z₂.1 := hLA.dist_le_mul z₁.1 z₂.1
        _ ≤ (L_A : ℝ) * dist z₁ z₂ := mul_le_mul_of_nonneg_left
          (by rw [Prod.dist_eq]; exact le_max_left _ _) L_A.coe_nonneg
        _ ≤ (L_b : ℝ) * dist z₁ z₂ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast le_max_right (1 : ℝ≥0) L_A) dist_nonneg
  obtain ⟨Φ, hΦ_sm, hΦ_zero, hΦ_ode, hΦ_grp⟩ := exists_smooth_global_flow hb_sm hb_lip
  obtain ⟨M_A, hMA⟩ := hA_supp.exists_bound_of_continuous hA_sm.continuous
  let M_A' : ℝ := max M_A 0
  have hMA' (x : V) : ‖A x‖ ≤ M_A' := (hMA x).trans (le_max_left _ _)
  let δ₀ : ℝ := min (1 / 2) (1 / (2 * (R₁ + M_A' + 1)))
  have hδ₀_pos : 0 < δ₀ := by
    have hden : 0 < 2 * (R₁ + M_A' + 1) := by
      have : 0 ≤ M_A' := le_max_right _ _
      linarith
    exact lt_min (by norm_num) (one_div_pos.mpr hden)
  have hδ₀_half : δ₀ ≤ 1 / 2 := min_le_left _ _
  have hΦ_conf : ∀ s ∈ Icc (-δ₀) δ₀, ∀ y ∈ Metric.closedBall (0 : P) R₁,
      Φ (s, y) ∈ Metric.closedBall (0 : P) R₂ := by
    intro s hs y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
    have hy1 : ‖y.1‖ ≤ R₁ := (le_max_left _ _).trans (by simpa [Prod.norm_def] using hy)
    have hy2 : ‖y.2‖ ≤ R₁ := (le_max_right _ _).trans (by simpa [Prod.norm_def] using hy)
    have hs_abs : |s| ≤ δ₀ := abs_le.mpr hs
    have hM0 : 0 ≤ M_A' := le_max_right _ _
    have hden_pos : 0 < 2 * (R₁ + M_A' + 1) := by linarith
    have hδ₀_le_inv : δ₀ ≤ 1 / (2 * (R₁ + M_A' + 1)) := min_le_right _ _
    have hM_mul : M_A' * δ₀ ≤ 1 / 2 := by
      calc
        M_A' * δ₀ ≤ M_A' * (1 / (2 * (R₁ + M_A' + 1))) := mul_le_mul_of_nonneg_left hδ₀_le_inv hM0
        _ ≤ (R₁ + M_A' + 1) * (1 / (2 * (R₁ + M_A' + 1))) := by
          gcongr; linarith
        _ = 1 / 2 := by field_simp [show R₁ + M_A' + 1 ≠ 0 by linarith]
    have hvel_bnd (τ : ℝ) (hτ : |τ| ≤ δ₀) : ‖(Φ (τ, y)).2‖ ≤ R₁ + 1 / 2 := by
      have hderiv_v (r : ℝ) : HasDerivAt (fun u => (Φ (u, y)).2) (A (Φ (r, y)).1) r := by
        simpa [b, Function.comp_def] using
          ((ContinuousLinearMap.snd ℝ V V).hasFDerivAt (x := Φ (r, y))).comp_hasDerivAt r
            (hΦ_ode r y)
      have hcont_v : Continuous (fun r : ℝ => A (Φ (r, y)).1) :=
        hA_sm.continuous.comp (hΦ_sm.continuous.fst.comp (continuous_id.prodMk continuous_const))
      have hftc : (∫ r in (0 : ℝ)..τ, A (Φ (r, y)).1) = (Φ (τ, y)).2 - (Φ (0, y)).2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv_v r)
          (hcont_v.intervalIntegrable 0 τ)
      have h_sub : (Φ (τ, y)).2 - y.2 = ∫ r in (0 : ℝ)..τ, A (Φ (r, y)).1 := by
        rw [hftc, hΦ_zero y]
      have hmv : ‖(Φ (τ, y)).2 - y.2‖ ≤ M_A' * |τ| := by
        rw [h_sub]
        simpa only [sub_zero] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ) fun r _ => hMA' _
      calc
        ‖(Φ (τ, y)).2‖ = ‖y.2 + ((Φ (τ, y)).2 - y.2)‖ := by rw [add_sub_cancel]
        _ ≤ ‖y.2‖ + ‖(Φ (τ, y)).2 - y.2‖ := norm_add_le _ _
        _ ≤ R₁ + M_A' * |τ| := add_le_add hy2 hmv
        _ ≤ R₁ + M_A' * δ₀ := by gcongr
        _ ≤ R₁ + 1 / 2 := by linarith
    have hpos_mul : (R₁ + 1 / 2) * δ₀ ≤ 1 / 2 := by
      calc
        (R₁ + 1 / 2) * δ₀ ≤ (R₁ + 1 / 2) * (1 / (2 * (R₁ + M_A' + 1))) :=
          mul_le_mul_of_nonneg_left hδ₀_le_inv (by linarith)
        _ ≤ (R₁ + M_A' + 1) * (1 / (2 * (R₁ + M_A' + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 1 / 2 := by field_simp [show R₁ + M_A' + 1 ≠ 0 by linarith]
    have hpos_bnd : ‖(Φ (s, y)).1‖ ≤ R₁ + 1 := by
      have hderiv_x (r : ℝ) : HasDerivAt (fun u => (Φ (u, y)).1) (Φ (r, y)).2 r := by
        simpa [b, Function.comp_def] using
          ((ContinuousLinearMap.fst ℝ V V).hasFDerivAt (x := Φ (r, y))).comp_hasDerivAt r
            (hΦ_ode r y)
      have hcont_x : Continuous (fun r : ℝ => (Φ (r, y)).2) :=
        hΦ_sm.continuous.snd.comp (continuous_id.prodMk continuous_const)
      have hftc : (∫ r in (0 : ℝ)..s, (Φ (r, y)).2) = (Φ (s, y)).1 - (Φ (0, y)).1 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv_x r)
          (hcont_x.intervalIntegrable 0 s)
      have h_sub : (Φ (s, y)).1 - y.1 = ∫ r in (0 : ℝ)..s, (Φ (r, y)).2 := by
        rw [hftc, hΦ_zero y]
      have hmv : ‖(Φ (s, y)).1 - y.1‖ ≤ (R₁ + 1 / 2) * |s| := by
        rw [h_sub]
        simpa only [sub_zero] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s) fun r hr =>
            hvel_bnd r (by
              rcases Set.mem_uIoc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact abs_le.mpr ⟨by linarith [abs_le.mp hs_abs], by linarith [abs_le.mp hs_abs]⟩
              · exact abs_le.mpr ⟨by linarith [abs_le.mp hs_abs], by linarith [abs_le.mp hs_abs]⟩)
      calc
        ‖(Φ (s, y)).1‖ = ‖y.1 + ((Φ (s, y)).1 - y.1)‖ := by rw [add_sub_cancel]
        _ ≤ ‖y.1‖ + ‖(Φ (s, y)).1 - y.1‖ := norm_add_le _ _
        _ ≤ R₁ + (R₁ + 1 / 2) * |s| := add_le_add hy1 hmv
        _ ≤ R₁ + (R₁ + 1 / 2) * δ₀ := by gcongr
        _ ≤ R₁ + 1 / 2 := by linarith
        _ ≤ R₁ + 1 := by linarith
    have hvel_s : ‖(Φ (s, y)).2‖ ≤ R₁ + 1 :=
      (hvel_bnd s hs_abs).trans (by linarith)
    simpa [Prod.norm_def, R₂] using max_le hpos_bnd hvel_s
  exact ⟨δ₀, Φ, hδ₀_pos, hδ₀_half, hA_sm, hA_supp, hΦ_sm, hΦ_zero, hΦ_ode, hΦ_grp,
    hA_eq, hΦ_conf, fun s hs z hz hmem => hz (by
      have h1 := hΦ_conf s hs (Φ (-s, z)) hmem
      rwa [← hΦ_grp s (-s) z, add_neg_cancel, hΦ_zero] at h1)⟩

private theorem flow_transport_integral_const
    {A : V → V} (hA : Continuous A)
    {Φ : ℝ × P → P} (hΦ_sm : ContDiff ℝ ∞ Φ)
    (hΦ_zero : ∀ z, Φ (0, z) = z)
    (hΦ_ode : ∀ t z, HasDerivAt (fun s => Φ (s, z)) ((Φ (t, z)).2, A (Φ (t, z)).1) t)
    (hΦ_grp : ∀ s t z, Φ (s + t, z) = Φ (s, Φ (t, z)))
    {g : P → ℝ} (hg_sm : ContDiff ℝ 1 g) (hg_c : HasCompactSupport g)
    (s : ℝ) :
    (∫ z : P, g (Φ (-s, z))) = ∫ z : P, g z := by
  let b : P → P := fun z => (z.2, A z.1)
  let ψ : ℝ → ℝ := fun u => ∫ z : P, g (Φ (-u, z))
  have h_deriv (u : ℝ) : HasDerivAt ψ 0 u := by
    let f : P → ℝ := fun w => g (Φ (-u, w))
    have hΦu_sm : ContDiff ℝ 1 (fun w : P => Φ (-u, w)) :=
      (hΦ_sm.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
    have hf_sm : ContDiff ℝ 1 f := hg_sm.comp hΦu_sm
    have hKf_c : IsCompact ((fun y : P => Φ (u, y)) '' tsupport g) :=
      hg_c.isCompact.image (hΦ_sm.continuous.comp (continuous_const.prodMk continuous_id))
    have hf_c : HasCompactSupport f := by
      refine HasCompactSupport.of_support_subset_isCompact hKf_c fun w hw => ?_
      refine ⟨Φ (-u, w), subset_tsupport g ?_, ?_⟩
      · exact fun h0 => hw (by dsimp [f]; rw [h0])
      · dsimp only
        rw [← hΦ_grp u (-u) w, add_neg_cancel, hΦ_zero]
    let K₀ : Set P := (fun q : ℝ × P => Φ q) '' (Icc (-1 : ℝ) 1 ×ˢ tsupport f)
    have hK₀_c : IsCompact K₀ :=
      (isCompact_Icc.prod hf_c.isCompact).image hΦ_sm.continuous
    have hK₀_cont : Continuous (fun w : P => ‖fderiv ℝ f w (b w)‖) := by
      have hb_cont : Continuous b := continuous_snd.prodMk (hA.comp continuous_fst)
      exact ((hf_sm.continuous_fderiv one_ne_zero).clm_apply hb_cont).norm
    obtain ⟨M, hM⟩ := hf_c.isCompact.bddAbove_image hK₀_cont.continuousOn
    let M₀ : ℝ := max M 0
    have hM₀ : 0 ≤ M₀ := le_max_right M 0
    let bound : P → ℝ := K₀.indicator (fun _ => M₀)
    have hbound_i : Integrable bound volume :=
      (integrableOn_const (C := M₀) hK₀_c.measure_lt_top.ne).integrable_indicator
        hK₀_c.measurableSet
    let F : ℝ → P → ℝ := fun t z => g (Φ (-t, z))
    let F' : ℝ → P → ℝ := fun t z => -(fderiv ℝ f (Φ (u - t, z)) (b (Φ (u - t, z))))
    have hF_eq (t : ℝ) (z : P) : F t z = f (Φ (u - t, z)) := by
      dsimp [F, f]
      rw [← hΦ_grp (-u) (u - t) z, show -u + (u - t) = -t by ring]
    have hF_diff (z : P) (t : ℝ) (_ht : t ∈ Metric.ball u 1) :
        HasDerivAt (fun τ => F τ z) (F' t z) t := by
      have h_sub : HasDerivAt (fun τ => u - τ) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub u
      have hΦ_d : HasDerivAt (fun τ => Φ (u - τ, z)) (-b (Φ (u - t, z))) t := by
        simpa [b, neg_one_smul, Function.comp_def] using (hΦ_ode (u - t) z).scomp t h_sub
      have hf_d := (hf_sm.differentiable one_ne_zero (Φ (u - t, z))).hasFDerivAt
      simpa [F', hF_eq, Function.comp_def, map_neg] using hf_d.comp_hasDerivAt t hΦ_d
    have hF_bnd (z : P) (t : ℝ) (ht : t ∈ Metric.ball u 1) : ‖F' t z‖ ≤ bound z := by
      by_cases hmem : Φ (u - t, z) ∈ tsupport f
      · have hz : z ∈ K₀ := by
          have htu : t - u ∈ Icc (-1 : ℝ) 1 := by
            rw [Metric.mem_ball, Real.dist_eq] at ht
            exact abs_le.mp ht.le
          refine ⟨(t - u, Φ (u - t, z)), ⟨htu, hmem⟩, ?_⟩
          dsimp only
          rw [← hΦ_grp (t - u) (u - t) z, show (t - u) + (u - t) = 0 by ring, hΦ_zero]
        have hle : ‖F' t z‖ ≤ M₀ := by
          change ‖-(fderiv ℝ f (Φ (u - t, z)) (b (Φ (u - t, z))))‖ ≤ M₀
          rw [norm_neg]
          exact (hM ⟨Φ (u - t, z), hmem, rfl⟩).trans (le_max_left M 0)
        simpa [bound, Set.indicator_of_mem hz] using hle
      · have h_ev : f =ᶠ[𝓝 (Φ (u - t, z))] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hmem] with w hw
          exact image_eq_zero_of_notMem_tsupport hw
        have hfd0 : fderiv ℝ f (Φ (u - t, z)) = 0 := by
          rw [h_ev.fderiv_eq]
          simp
        change ‖-(fderiv ℝ f (Φ (u - t, z)) (b (Φ (u - t, z))))‖ ≤ bound z
        rw [hfd0, zero_apply, neg_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => hM₀) z
    have hF_meas (t : ℝ) : AEStronglyMeasurable (F t) volume :=
      (hg_sm.continuous.comp (hΦ_sm.continuous.comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    have hF_int : Integrable (F u) volume := by
      refine (hg_sm.continuous.comp (hΦ_sm.continuous.comp
        (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport ?_
      change HasCompactSupport f
      exact hf_c
    have hF'_meas : AEStronglyMeasurable (F' u) volume := by
      have h_eq' : F' u = fun z => -(fderiv ℝ f z (b z)) := by
        ext z; simp [F', sub_self, hΦ_zero]
      rw [h_eq']
      have hb_cont : Continuous b := continuous_snd.prodMk (hA.comp continuous_fst)
      exact ((hf_sm.continuous_fderiv one_ne_zero).clm_apply hb_cont).neg.aestronglyMeasurable
    obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds u zero_lt_one) (Eventually.of_forall hF_meas) hF_int hF'_meas
      (Eventually.of_forall fun z t ht => hF_bnd z t ht) hbound_i
      (Eventually.of_forall fun z t ht => hF_diff z t ht)
    have h_int_zero : (∫ z : P, F' u z) = 0 := by
      have h_eq' : (fun z => F' u z) = fun z => -(fderiv ℝ f z (z.2, A z.1)) := by
        ext z; simp [F', sub_self, hΦ_zero, b]
      rw [h_eq', integral_neg,
        (integrable_and_integral_fderiv_separated_drift_eq_zero hA hf_sm hf_c).2, neg_zero]
    rwa [h_int_zero] at hderiv
  have h_ftc : (∫ _t in (0 : ℝ)..s, (0 : ℝ)) = ψ s - ψ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h_deriv u) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h_ftc
  have hψ0 : ψ 0 = ∫ z : P, g z := by simp [ψ, hΦ_zero]
  linarith

private theorem flow_transport_endpoint_hasDerivAt
    {A : V → V} (hA : Continuous A)
    {Φ : ℝ × P → P} (hΦ_sm : ContDiff ℝ ∞ Φ)
    (hΦ_zero : ∀ z, Φ (0, z) = z)
    (hΦ_ode : ∀ t z, HasDerivAt (fun s => Φ (s, z)) ((Φ (t, z)).2, A (Φ (t, z)).1) t)
    (hΦ_grp : ∀ s t z, Φ (s + t, z) = Φ (s, Φ (t, z)))
    {g : P → ℝ} (hg_sm : ContDiff ℝ 1 g) (hg_c : HasCompactSupport g)
    {φ : Z → ℝ} (hφ_sm : ContDiff ℝ 1 φ)
    (t₀ u : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ z : P, φ (t, z) * g (Φ (-(t - t₀), z)))
      (∫ z : P, g (Φ (-(u - t₀), z)) * fderiv ℝ φ (u, z) (1, ((z.2, A z.1) : P))) u := by
  let b : P → P := fun z => (z.2, A z.1)
  have hb_cont : Continuous b := continuous_snd.prodMk (hA.comp continuous_fst)
  let f : P → ℝ := fun w => g (Φ (-(u - t₀), w))
  have hΦu_sm : ContDiff ℝ 1 (fun w : P => Φ (-(u - t₀), w)) :=
    (hΦ_sm.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hf_sm : ContDiff ℝ 1 f := hg_sm.comp hΦu_sm
  have hKf_c : IsCompact ((fun y : P => Φ (u - t₀, y)) '' tsupport g) :=
    hg_c.isCompact.image (hΦ_sm.continuous.comp (continuous_const.prodMk continuous_id))
  have hf_c : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact hKf_c fun w hw => ?_
    refine ⟨Φ (-(u - t₀), w), subset_tsupport g ?_, ?_⟩
    · exact fun h0 => hw (by dsimp [f]; rw [h0])
    · dsimp only
      rw [← hΦ_grp (u - t₀) (-(u - t₀)) w, add_neg_cancel, hΦ_zero]
  let K₀ : Set P := (fun q : ℝ × P => Φ q) '' (Icc (-1 : ℝ) 1 ×ˢ tsupport f)
  have hK₀_c : IsCompact K₀ :=
    (isCompact_Icc.prod hf_c.isCompact).image hΦ_sm.continuous
  have hKu_c : IsCompact (Icc (u - 1) (u + 1) ×ˢ K₀) := isCompact_Icc.prod hK₀_c
  obtain ⟨M_φ, hM_φ⟩ := hKu_c.bddAbove_image
    (((hφ_sm.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const : Continuous fun _ : Z => ((1 : ℝ), (0 : P)))).norm.continuousOn)
  obtain ⟨M_f, hM_f⟩ := hf_c.isCompact.bddAbove_image hf_sm.continuous.norm.continuousOn
  obtain ⟨M_df, hM_df⟩ := hf_c.isCompact.bddAbove_image
    (((hf_sm.continuous_fderiv one_ne_zero).clm_apply hb_cont).norm.continuousOn)
  obtain ⟨M_p, hM_p⟩ := hKu_c.bddAbove_image hφ_sm.continuous.norm.continuousOn
  have hM₀_nn : 0 ≤ max M_φ 0 * max M_f 0 + max M_p 0 * max M_df 0 := by positivity
  let bound : P → ℝ := K₀.indicator (fun _ => max M_φ 0 * max M_f 0 + max M_p 0 * max M_df 0)
  have hbound_i : Integrable bound volume :=
    (integrableOn_const (C := max M_φ 0 * max M_f 0 + max M_p 0 * max M_df 0)
      hK₀_c.measure_lt_top.ne).integrable_indicator hK₀_c.measurableSet
  let F : ℝ → P → ℝ := fun t z => φ (t, z) * g (Φ (-(t - t₀), z))
  let F' : ℝ → P → ℝ := fun t z =>
    (fderiv ℝ φ (t, z) ((1 : ℝ), (0 : P))) * f (Φ (u - t, z)) -
      φ (t, z) * fderiv ℝ f (Φ (u - t, z)) (b (Φ (u - t, z)))
  have hF_eq (t : ℝ) (z : P) : F t z = φ (t, z) * f (Φ (u - t, z)) := by
    dsimp [F, f]
    rw [← hΦ_grp (-(u - t₀)) (u - t) z, show -(u - t₀) + (u - t) = -(t - t₀) by ring]
  have hF_diff (z : P) (t : ℝ) (_ht : t ∈ Metric.ball u 1) :
      HasDerivAt (fun τ => F τ z) (F' t z) t := by
    have hφ_d : HasDerivAt (fun τ => φ (τ, z)) (fderiv ℝ φ (t, z) ((1 : ℝ), (0 : P))) t := by
      have h_pair : HasDerivAt (fun τ => (τ, z)) ((1 : ℝ), (0 : P)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
      have hφ_f := (hφ_sm.differentiable one_ne_zero (t, z)).hasFDerivAt
      simpa [Function.comp_def] using hφ_f.comp_hasDerivAt t h_pair
    have h_sub : HasDerivAt (fun τ => u - τ) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub u
    have hΦ_d : HasDerivAt (fun τ => Φ (u - τ, z)) (-b (Φ (u - t, z))) t := by
      simpa [b, neg_one_smul, Function.comp_def] using (hΦ_ode (u - t) z).scomp t h_sub
    have hf_d : HasDerivAt (fun τ => f (Φ (u - τ, z)))
        (-(fderiv ℝ f (Φ (u - t, z)) (b (Φ (u - t, z))))) t := by
      have hf_w := (hf_sm.differentiable one_ne_zero (Φ (u - t, z))).hasFDerivAt
      simpa [Function.comp_def, map_neg] using hf_w.comp_hasDerivAt t hΦ_d
    simpa only [F', hF_eq, sub_eq_add_neg, mul_neg] using hφ_d.fun_mul hf_d
  have hF_bnd (z : P) (t : ℝ) (ht : t ∈ Metric.ball u 1) : ‖F' t z‖ ≤ bound z := by
    have ht_icc : t ∈ Icc (u - 1) (u + 1) := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      constructor <;> linarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2]
    by_cases hmem : Φ (u - t, z) ∈ tsupport f
    · have hz : z ∈ K₀ := by
        have htu : t - u ∈ Icc (-1 : ℝ) 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at ht
          exact abs_le.mp ht.le
        refine ⟨(t - u, Φ (u - t, z)), ⟨htu, hmem⟩, ?_⟩
        dsimp only
        rw [← hΦ_grp (t - u) (u - t) z, show (t - u) + (u - t) = 0 by ring, hΦ_zero]
      have hzK : (t, z) ∈ Icc (u - 1) (u + 1) ×ˢ K₀ := ⟨ht_icc, hz⟩
      have h1 : ‖fderiv ℝ φ (t, z) ((1 : ℝ), (0 : P))‖ ≤ max M_φ 0 :=
        (hM_φ ⟨(t, z), hzK, rfl⟩).trans (le_max_left _ _)
      have h2 : ‖f (Φ (u - t, z))‖ ≤ max M_f 0 :=
        (hM_f ⟨Φ (u - t, z), hmem, rfl⟩).trans (le_max_left _ _)
      have h3 : ‖φ (t, z)‖ ≤ max M_p 0 :=
        (hM_p ⟨(t, z), hzK, rfl⟩).trans (le_max_left _ _)
      have h4 : ‖fderiv ℝ f (Φ (u - t, z)) (b (Φ (u - t, z)))‖ ≤ max M_df 0 :=
        (hM_df ⟨Φ (u - t, z), hmem, rfl⟩).trans (le_max_left _ _)
      have hle : ‖F' t z‖ ≤ max M_φ 0 * max M_f 0 + max M_p 0 * max M_df 0 := by
        change ‖(fderiv ℝ φ (t, z)) (1, 0) * f (Φ (u - t, z)) -
          φ (t, z) * (fderiv ℝ f (Φ (u - t, z))) (b (Φ (u - t, z)))‖ ≤ _
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _))
          (mul_le_mul h3 h4 (norm_nonneg _) (le_max_right _ _))
      simpa [bound, Set.indicator_of_mem hz] using hle
    · have h_ev : f =ᶠ[𝓝 (Φ (u - t, z))] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hmem] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      have hf0 : f (Φ (u - t, z)) = 0 := image_eq_zero_of_notMem_tsupport hmem
      have hfd0 : fderiv ℝ f (Φ (u - t, z)) = 0 := by rw [h_ev.fderiv_eq]; simp
      change ‖(fderiv ℝ φ (t, z)) (1, 0) * f (Φ (u - t, z)) -
        φ (t, z) * (fderiv ℝ f (Φ (u - t, z))) (b (Φ (u - t, z)))‖ ≤ bound z
      rw [hf0, mul_zero, hfd0, zero_apply, mul_zero, sub_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hM₀_nn) z
  have hF_meas (t : ℝ) : AEStronglyMeasurable (F t) volume :=
    ((hφ_sm.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (hg_sm.continuous.comp (hΦ_sm.continuous.comp
        (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  have hF_int : Integrable (F u) volume := by
    have h_eq_u : F u = fun z => φ (u, z) * f z := by ext z; rw [hF_eq u z, sub_self, hΦ_zero]
    rw [h_eq_u]
    exact ((hφ_sm.continuous.comp (continuous_const.prodMk continuous_id)).mul
      hf_sm.continuous).integrable_of_hasCompactSupport hf_c.mul_left
  have hF'_meas : AEStronglyMeasurable (F' u) volume := by
    have h_eq' : F' u = fun z =>
        (fderiv ℝ φ (u, z) ((1 : ℝ), (0 : P))) * f z - φ (u, z) * fderiv ℝ f z (b z) := by
      ext z; simp [F', sub_self, hΦ_zero]
    rw [h_eq']
    have h1 : Continuous (fun z : P => (fderiv ℝ φ (u, z) ((1 : ℝ), (0 : P))) * f z) :=
      ((hφ_sm.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id) |>.clm_apply
        continuous_const).mul hf_sm.continuous
    have h2 : Continuous (fun z : P => φ (u, z) * fderiv ℝ f z (b z)) :=
      (hφ_sm.continuous.comp (continuous_const.prodMk continuous_id)).mul
        ((hf_sm.continuous_fderiv one_ne_zero).clm_apply hb_cont)
    exact (h1.sub h2).aestronglyMeasurable
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds u zero_lt_one) (Eventually.of_forall hF_meas) hF_int hF'_meas
    (Eventually.of_forall fun z t ht => hF_bnd z t ht) hbound_i
    (Eventually.of_forall fun z t ht => hF_diff z t ht)
  have hh_int : (∫ z : P, fderiv ℝ (fun w => φ (u, w) * f w) z (b z)) = 0 :=
    (integrable_and_integral_fderiv_separated_drift_eq_zero hA
      ((hφ_sm.comp (contDiff_const.prodMk contDiff_id)).mul hf_sm) hf_c.mul_left).2
  have hprod_deriv (z : P) :
      fderiv ℝ (fun w => φ (u, w) * f w) z (b z) =
        fderiv ℝ φ (u, z) ((0 : ℝ), b z) * f z + φ (u, z) * fderiv ℝ f z (b z) := by
    have hφ_z : HasFDerivAt (fun w : P => φ (u, w))
        ((fderiv ℝ φ (u, z)).comp (ContinuousLinearMap.inr ℝ ℝ P)) z := by
      have hinr : HasFDerivAt (fun w : P => (u, w)) (ContinuousLinearMap.inr ℝ ℝ P) z :=
        (hasFDerivAt_const u z).prodMk (hasFDerivAt_id z)
      exact ((hφ_sm.differentiable one_ne_zero (u, z)).hasFDerivAt).comp z hinr
    have hf_z : HasFDerivAt f (fderiv ℝ f z) z := (hf_sm.differentiable one_ne_zero z).hasFDerivAt
    have hh_z := hφ_z.fun_mul hf_z
    rw [hh_z.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, smul_eq_mul]
    ring
  have hI1 : Integrable (fun z : P => (fderiv ℝ φ (u, z) ((1 : ℝ), (0 : P))) * f z) volume :=
    (((hφ_sm.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id) |>.clm_apply
      continuous_const).mul hf_sm.continuous).integrable_of_hasCompactSupport hf_c.mul_left
  have hc_fb : HasCompactSupport (fun z : P => fderiv ℝ f z (b z)) :=
    HasCompactSupport.of_support_subset_isCompact hf_c.isCompact fun z hz => by
      by_contra h0
      have h_ev : f =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h0] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      have hfd0 : fderiv ℝ f z = 0 := by rw [h_ev.fderiv_eq]; simp
      exact hz (by dsimp only; rw [hfd0, zero_apply])
  have hI2 : Integrable (fun z : P => φ (u, z) * fderiv ℝ f z (b z)) volume :=
    ((hφ_sm.continuous.comp (continuous_const.prodMk continuous_id)).mul
      ((hf_sm.continuous_fderiv one_ne_zero).clm_apply hb_cont)).integrable_of_hasCompactSupport
      hc_fb.mul_left
  have hI0 : Integrable (fun z : P => fderiv ℝ φ (u, z) ((0 : ℝ), b z) * f z) volume :=
    (((hφ_sm.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id) |>.clm_apply
      (continuous_const.prodMk hb_cont)).mul hf_sm.continuous).integrable_of_hasCompactSupport
      hf_c.mul_left
  have h_fub_zero : (∫ z : P, fderiv ℝ φ (u, z) ((0 : ℝ), b z) * f z) +
      (∫ z : P, φ (u, z) * fderiv ℝ f z (b z)) = 0 := by
    rw [← integral_add hI0 hI2]
    simpa only [← hprod_deriv] using hh_int
  have h_eq1 : (∫ z : P, F' u z) =
      (∫ z : P, (fderiv ℝ φ (u, z) ((1 : ℝ), (0 : P))) * f z) -
        ∫ z : P, φ (u, z) * fderiv ℝ f z (b z) := by
    have h_eq_F' : (fun z => F' u z) = fun z =>
        (fderiv ℝ φ (u, z) ((1 : ℝ), (0 : P))) * f z - φ (u, z) * fderiv ℝ f z (b z) := by
      ext z; simp [F', sub_self, hΦ_zero]
    rw [h_eq_F', integral_sub hI1 hI2]
  have h_neg : -(∫ z : P, φ (u, z) * fderiv ℝ f z (b z)) =
      ∫ z : P, fderiv ℝ φ (u, z) ((0 : ℝ), b z) * f z :=
    (eq_neg_of_add_eq_zero_left h_fub_zero).symm
  have h_rhs_eq : (∫ z : P, F' u z) =
      ∫ z : P, g (Φ (-(u - t₀), z)) * fderiv ℝ φ (u, z) ((1 : ℝ), b z) := by
    rw [h_eq1, sub_eq_add_neg, h_neg, ← integral_add hI1 hI0]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hadd : fderiv ℝ φ (u, z) ((1 : ℝ), (0 : P)) +
        fderiv ℝ φ (u, z) ((0 : ℝ), b z) = fderiv ℝ φ (u, z) ((1 : ℝ), b z) := by
      rw [← map_add]
      simp [Prod.mk_add_mk]
    dsimp only [f]
    rw [← add_mul, hadd, mul_comm]
  rw [h_rhs_eq] at hderiv
  exact hderiv

private theorem flow_transport_endpoint_integral
    {A : V → V} (hA : Continuous A)
    {Φ : ℝ × P → P} (hΦ_sm : ContDiff ℝ ∞ Φ)
    (hΦ_zero : ∀ z, Φ (0, z) = z)
    (hΦ_ode : ∀ t z, HasDerivAt (fun s => Φ (s, z)) ((Φ (t, z)).2, A (Φ (t, z)).1) t)
    (hΦ_grp : ∀ s t z, Φ (s + t, z) = Φ (s, Φ (t, z)))
    {g : P → ℝ} (hg_sm : ContDiff ℝ 1 g) (hg_c : HasCompactSupport g)
    {φ : Z → ℝ} (hφ_sm : ContDiff ℝ 1 φ) (hφ_c : HasCompactSupport φ)
    {a c : ℝ} (hac : a ≤ c) (t₀ : ℝ) :
    (∫ z : P, φ (c, z) * g (Φ (-(c - t₀), z))) -
      (∫ z : P, φ (a, z) * g (Φ (-(a - t₀), z))) =
      ∫ τ in Ioo a c, ∫ z : P,
        g (Φ (-(τ - t₀), z)) * fderiv ℝ φ (τ, z) (1, ((z.2, A z.1) : P)) := by
  let b : P → P := fun z => (z.2, A z.1)
  have hb_cont : Continuous b := continuous_snd.prodMk (hA.comp continuous_fst)
  let K_z : Set P := Prod.snd '' tsupport φ
  have hKz_c : IsCompact K_z := hφ_c.isCompact.image continuous_snd
  obtain ⟨M₁, hM₁⟩ := hg_c.isCompact.bddAbove_image hg_sm.continuous.norm.continuousOn
  obtain ⟨M₂, hM₂⟩ := hφ_c.isCompact.bddAbove_image
    (((hφ_sm.continuous_fderiv one_ne_zero).clm_apply
      ((continuous_const : Continuous fun _ : Z => (1 : ℝ)).prodMk
        (hb_cont.comp continuous_snd))).norm.continuousOn)
  have hM0 : 0 ≤ max M₁ 0 * max M₂ 0 := by positivity
  let bnd : P → ℝ := K_z.indicator (fun _ => max M₁ 0 * max M₂ 0)
  have hbnd_i : Integrable bnd volume :=
    (integrableOn_const (C := max M₁ 0 * max M₂ 0)
      hKz_c.measure_lt_top.ne).integrable_indicator hKz_c.measurableSet
  have h_deriv_cont : Continuous (fun τ : ℝ =>
      ∫ z : P, g (Φ (-(τ - t₀), z)) * fderiv ℝ φ (τ, z) (1, b z)) := by
    refine continuous_of_dominated (bound := bnd) ?_ ?_ hbnd_i ?_
    · intro τ
      exact ((hg_sm.continuous.comp (hΦ_sm.continuous.comp
        (continuous_const.prodMk continuous_id))).mul
        (((hφ_sm.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)).clm_apply
          (continuous_const.prodMk hb_cont))).aestronglyMeasurable
    · intro τ
      refine Eventually.of_forall fun z => ?_
      by_cases hφ_mem : (τ, z) ∈ tsupport φ
      · have hz : z ∈ K_z := ⟨(τ, z), hφ_mem, rfl⟩
        have h2 : ‖fderiv ℝ φ (τ, z) (1, b z)‖ ≤ max M₂ 0 :=
          (hM₂ ⟨(τ, z), hφ_mem, rfl⟩).trans (le_max_left _ _)
        have h1 : ‖g (Φ (-(τ - t₀), z))‖ ≤ max M₁ 0 := by
          by_cases hg_mem : Φ (-(τ - t₀), z) ∈ tsupport g
          · exact (hM₁ ⟨Φ (-(τ - t₀), z), hg_mem, rfl⟩).trans (le_max_left _ _)
          · rw [image_eq_zero_of_notMem_tsupport hg_mem, norm_zero]
            exact le_max_right _ _
        dsimp only [bnd]
        rw [Set.indicator_of_mem hz, norm_mul]
        exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
      · have h_ev : φ =ᶠ[𝓝 (τ, z)] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hφ_mem] with w hw
          exact image_eq_zero_of_notMem_tsupport hw
        have hfd0 : fderiv ℝ φ (τ, z) = 0 := by rw [h_ev.fderiv_eq]; simp
        rw [hfd0, zero_apply, mul_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => hM0) z
    · refine Eventually.of_forall fun z => ?_
      have h_t_g : Continuous (fun τ : ℝ => g (Φ (-(τ - t₀), z))) :=
        hg_sm.continuous.comp (hΦ_sm.continuous.comp
          ((continuous_id.sub continuous_const).neg.prodMk continuous_const))
      have h_t_φ : Continuous (fun τ : ℝ => fderiv ℝ φ (τ, z) (1, b z)) :=
        ((hφ_sm.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)).clm_apply
          continuous_const
      exact h_t_g.mul h_t_φ
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ => flow_transport_endpoint_hasDerivAt hA hΦ_sm hΦ_zero hΦ_ode hΦ_grp
      hg_sm hg_c hφ_sm t₀ τ)
    (h_deriv_cont.intervalIntegrable a c)
  rw [intervalIntegral.integral_of_le hac, integral_Ioc_eq_integral_Ioo] at h_ftc
  exact h_ftc.symm

end HamiltonianExtension

section ExtendedWeakPDE

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

private theorem prod_volume_restrict_Ioo (a b : ℝ) :
    ((volume : Measure ℝ).restrict (Ioo a b)).prod (volume : Measure P) =
      (volume : Measure Z).restrict (Ioo a b ×ˢ (univ : Set P)) := by
  rw [← Measure.restrict_univ (μ := (volume : Measure P)),
    Measure.prod_restrict (Ioo a b) (univ : Set P),
    ← Measure.volume_eq_prod (α := ℝ) (β := P)]

private theorem measure_prod_Icc_closedBall_lt_top (a b c d R : ℝ) :
    (((volume : Measure ℝ).restrict (Ioo a b)).prod (volume : Measure P))
        (Icc c d ×ˢ Metric.closedBall (0 : P) R) < ⊤ := by
  rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc]
  exact ENNReal.mul_lt_top
    ((measure_mono inter_subset_left).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
    (isCompact_closedBall (0 : P) R).measure_lt_top

private noncomputable def extendedDensity (T : ℝ) (Φ : ℝ × P → P) (ρ_ε : Z → ℝ) : Z → ℝ :=
  fun p => if p.1 < 0 then ρ_ε (0, Φ (-p.1, p.2)) else
    if p.1 ≤ T then ρ_ε p else ρ_ε (T, Φ (-(p.1 - T), p.2))

private noncomputable def extendedField (T : ℝ) (F_ε : Z → V) : Z → V :=
  fun p => if p.1 ∈ Ioo 0 T then F_ε p else 0

private noncomputable def extendedCurrent (U : V → ℝ) (ρ_ext : Z → ℝ) (F_ext : Z → V) : Z → Z :=
  fun p => (ρ_ext p, (ρ_ext p • p.2.2, -(ρ_ext p • gradient U p.2.1) + F_ext p))

private theorem extendedDensity_props
    {T : ℝ} (hT : 0 ≤ T) {A : V → V} (hA : Continuous A)
    {Φ : ℝ × P → P} (hΦ_sm : ContDiff ℝ ∞ Φ)
    (hΦ_zero : ∀ z, Φ (0, z) = z)
    (hΦ_ode : ∀ t z, HasDerivAt (fun s => Φ (s, z)) ((Φ (t, z)).2, A (Φ (t, z)).1) t)
    (hΦ_grp : ∀ s t z, Φ (s + t, z) = Φ (s, Φ (t, z)))
    {R₁ δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hΦ_out : ∀ s ∈ Icc (-δ₀) δ₀, ∀ z ∉ Metric.closedBall (0 : P) (R₁ + 1),
      Φ (-s, z) ∉ Metric.closedBall (0 : P) R₁)
    (ρ_ε : Z → ℝ)
    (hρ_cont : Continuous ρ_ε)
    (hρ_sm : ∀ t : ℝ, ContDiff ℝ ∞ (fun z : P => ρ_ε (t, z)))
    (hρ_nn : ∀ p, 0 ≤ ρ_ε p)
    (hρ_mass : ∀ t : ℝ, (∫ z : P, ρ_ε (t, z)) = 1)
    (hρ_supp : ∀ t ∈ Icc 0 T, ∀ z ∉ Metric.closedBall (0 : P) R₁, ρ_ε (t, z) = 0) :
    let ρ_ext := extendedDensity T Φ ρ_ε
    Continuous ρ_ext ∧ (∀ p, 0 ≤ ρ_ext p) ∧
      (∀ τ ∈ Icc (-δ₀) (T + δ₀), ∀ z ∉ Metric.closedBall (0 : P) (R₁ + 1), ρ_ext (τ, z) = 0) ∧
      (∀ τ ∈ Icc (-δ₀) (T + δ₀), (∫ z : P, ρ_ext (τ, z)) = 1) := by
  intro ρ_ext
  have h_mid : Continuous (fun p : Z =>
      if p.1 ≤ T then ρ_ε p else ρ_ε (T, Φ (-(p.1 - T), p.2))) := by
    refine Continuous.if_le hρ_cont ?_ continuous_fst continuous_const fun p hp => ?_
    · exact hρ_cont.comp (continuous_const.prodMk
        (hΦ_sm.continuous.comp ((continuous_fst.sub continuous_const).neg.prodMk continuous_snd)))
    · have hp_eq : p = (T, p.2) := Prod.ext hp rfl
      rw [hp_eq, sub_self, neg_zero, hΦ_zero]
  have h_full_eq : ρ_ext = fun p : Z =>
      if p.1 ≤ 0 then ρ_ε (0, Φ (-p.1, p.2))
      else if p.1 ≤ T then ρ_ε p else ρ_ε (T, Φ (-(p.1 - T), p.2)) := by
    ext p
    dsimp only [ρ_ext, extendedDensity]
    by_cases h1 : p.1 < 0
    · simp only [h1, h1.le, ↓reduceIte]
    · by_cases h2 : p.1 = 0
      · have hp_eq : p = (0, p.2) := Prod.ext h2 rfl
        rw [hp_eq]
        simp only [lt_irrefl, le_rfl, hT, ↓reduceIte, neg_zero, hΦ_zero]
      · have h3 : ¬p.1 ≤ 0 := fun h => h1 (lt_of_le_of_ne h h2)
        simp only [h1, h3, ↓reduceIte]
  have h_cont : Continuous ρ_ext := by
    rw [h_full_eq]
    refine Continuous.if_le ?_ h_mid continuous_fst continuous_const fun p hp => ?_
    · exact hρ_cont.comp (continuous_const.prodMk
        (hΦ_sm.continuous.comp (continuous_fst.neg.prodMk continuous_snd)))
    · have hp_eq : p = (0, p.2) := Prod.ext hp rfl
      rw [hp_eq]
      simp only [hT, ↓reduceIte, neg_zero, hΦ_zero]
  have h_nn (p : Z) : 0 ≤ ρ_ext p := by
    dsimp only [ρ_ext, extendedDensity]
    split_ifs <;> exact hρ_nn _
  have h_supp (τ : ℝ) (hτ : τ ∈ Icc (-δ₀) (T + δ₀))
      (z : P) (hz : z ∉ Metric.closedBall (0 : P) (R₁ + 1)) : ρ_ext (τ, z) = 0 := by
    dsimp only [ρ_ext, extendedDensity]
    split_ifs with hlt hle
    · refine hρ_supp 0 ⟨le_rfl, hT⟩ _ (hΦ_out τ ⟨hτ.1, hlt.le.trans hδ₀.le⟩ z hz)
    · exact hρ_supp τ ⟨not_lt.mp hlt, hle⟩ z fun hmem =>
        hz (Metric.closedBall_subset_closedBall (by linarith) hmem)
    · refine hρ_supp T ⟨hT, le_rfl⟩ _
        (hΦ_out (τ - T) ⟨by linarith [not_le.mp hle, hδ₀.le], by linarith [hτ.2]⟩ z hz)
  have h_mass (τ : ℝ) (_hτ : τ ∈ Icc (-δ₀) (T + δ₀)) : (∫ z : P, ρ_ext (τ, z)) = 1 := by
    dsimp only [ρ_ext, extendedDensity]
    split_ifs with hlt hle
    · have hc0 : HasCompactSupport (fun w : P => ρ_ε (0, w)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) R₁) fun w hw => by
          by_contra hnot
          exact hw (hρ_supp 0 ⟨le_rfl, hT⟩ w hnot)
      rw [flow_transport_integral_const hA hΦ_sm hΦ_zero hΦ_ode hΦ_grp
        ((hρ_sm 0).of_le (by simp)) hc0 τ, hρ_mass 0]
    · exact hρ_mass τ
    · have hcT : HasCompactSupport (fun w : P => ρ_ε (T, w)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) R₁) fun w hw => by
          by_contra hnot
          exact hw (hρ_supp T ⟨hT, le_rfl⟩ w hnot)
      rw [flow_transport_integral_const hA hΦ_sm hΦ_zero hΦ_ode hΦ_grp
        ((hρ_sm T).of_le (by simp)) hcT (τ - T), hρ_mass T]
  exact ⟨h_cont, h_nn, h_supp, h_mass⟩

private theorem extended_interior_weak_integral
    {T R₁ : ℝ} (hT : 0 ≤ T) {U : V → ℝ} (hU : ContDiff ℝ ∞ U)
    (ν_ε : C(Icc 0 T, ProbabilityMeasure P)) (ρ_ε : Z → ℝ) (F_ε : Z → V)
    (hρ_cont : Continuous ρ_ε)
    (hρ_nn : ∀ p, 0 ≤ ρ_ε p)
    (hρ_supp : ∀ t ∈ Icc 0 T, ∀ z ∉ Metric.closedBall (0 : P) R₁, ρ_ε (t, z) = 0)
    (hν_vol : ∀ t : Icc 0 T, (ν_ε t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ_ε (t.1, z))))
    (hF_vac : ∀ p, ρ_ε p = 0 → F_ε p = 0)
    (hPDE : HasWeakDivergenceZero ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun p => (ρ_ε p, (ρ_ε p • p.2.2, -(ρ_ε p • gradient U p.2.1) + F_ε p))))
    (hF_i : Integrable F_ε (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume))
    {Ω_ext : Opens Z} (φ : 𝓓(Ω_ext, ℝ)) :
    (∫ p, fderiv ℝ φ p (ρ_ε p, (ρ_ε p • p.2.2, -(ρ_ε p • gradient U p.2.1) + F_ε p))
      ∂(((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume)) =
      (∫ z : P, φ (T, z) ∂(ν_ε ⟨T, ⟨hT, le_rfl⟩⟩ : Measure P)) -
        (∫ z : P, φ (0, z) ∂(ν_ε ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P)) := by
  let Ω₀ : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
  let μ₀ : Measure Z := ((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume
  have hμ₀_eq : μ₀ = (volume : Measure Z).restrict Ω₀ := prod_volume_restrict_Ioo 0 T
  let b_ε : Z → P := fun p =>
    if ρ_ε p = 0 then (0, 0) else (p.2.2, -(gradient U p.2.1) + (ρ_ε p)⁻¹ • F_ε p)
  let J_ε : Z → Z := fun p => (ρ_ε p, (ρ_ε p • p.2.2, -(ρ_ε p • gradient U p.2.1) + F_ε p))
  have hsmul_eq (p : Z) : ρ_ε p • ((1 : ℝ), b_ε p) = J_ε p := by
    dsimp only [b_ε, J_ε]
    by_cases h0 : ρ_ε p = 0
    · ext <;> simp [h0, hF_vac p h0]
    · simp only [h0, ↓reduceIte, Prod.smul_mk, smul_eq_mul, mul_one, smul_add,
        smul_neg, smul_inv_smul₀ h0]
  have hocc_wd : occupationMeasure hT ν_ε = μ₀.withDensity (fun p => ENNReal.ofReal (ρ_ε p)) :=
    occupationMeasure_eq_withDensity_prod_of_aemeasurable hT ν_ε volume
      hρ_cont.measurable.aemeasurable fun t => hν_vol t
  have hJ_int : Integrable J_ε μ₀ := by
    have hK₀ : IsCompact (Icc 0 T ×ˢ Metric.closedBall (0 : P) R₁) :=
      isCompact_Icc.prod (isCompact_closedBall (0 : P) R₁)
    have hgrad_cont : Continuous (gradient U) :=
      (contDiff_gradient_of_smooth hU).continuous
    have hJ0_cont : Continuous (fun p : Z => (ρ_ε p, (ρ_ε p • p.2.2, -(ρ_ε p • gradient U p.2.1)))) :=
      hρ_cont.prodMk ((hρ_cont.smul continuous_snd.snd).prodMk
        ((hρ_cont.smul (hgrad_cont.comp continuous_snd.fst)).neg))
    obtain ⟨M, hM⟩ := hK₀.bddAbove_image hJ0_cont.norm.continuousOn
    have hJ0_i : Integrable (fun p : Z => (ρ_ε p, (ρ_ε p • p.2.2, -(ρ_ε p • gradient U p.2.1)))) μ₀ := by
      let bnd : Z → ℝ := (Icc 0 T ×ˢ Metric.closedBall (0 : P) R₁).indicator (fun _ => max M 0)
      have hbnd_i : Integrable bnd μ₀ :=
        (integrableOn_const (C := max M 0)
          (measure_prod_Icc_closedBall_lt_top 0 T 0 T R₁).ne).integrable_indicator
          (measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet)
      refine hbnd_i.mono' hJ0_cont.aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
        with p hp
      by_cases hz : p.2 ∈ Metric.closedBall (0 : P) R₁
      · have hpK : p ∈ Icc 0 T ×ˢ Metric.closedBall (0 : P) R₁ := ⟨Ioo_subset_Icc_self hp, hz⟩
        dsimp only [bnd]
        rw [Set.indicator_of_mem hpK]
        exact (hM ⟨p, hpK, rfl⟩).trans (le_max_left _ _)
      · have h0 := hρ_supp p.1 (Ioo_subset_Icc_self hp) p.2 hz
        simp only [h0, zero_smul, neg_zero]
        change ‖(0 : Z)‖ ≤ bnd p
        rw [norm_zero]
        exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) p
    have hF_pad : Integrable (fun p : Z => ((0 : ℝ), ((0 : V), F_ε p))) μ₀ :=
      (integrable_zero _ _ _).prodMk ((integrable_zero _ _ _).prodMk hF_i)
    simpa only [J_ε, Prod.mk_add_mk, add_zero, zero_add] using hJ0_i.fun_add hF_pad
  have hb_aem : AEStronglyMeasurable (fun p : Z => ((1 : ℝ), b_ε p)) μ₀ := by
    have hgrad_cont : Continuous (gradient U) := (contDiff_gradient_of_smooth hU).continuous
    have hs_m : MeasurableSet {p : Z | ρ_ε p = 0} :=
      hρ_cont.measurable (measurableSet_singleton 0)
    have h_nz : AEStronglyMeasurable (fun p : Z =>
        (p.2.2, -(gradient U p.2.1) + (ρ_ε p)⁻¹ • F_ε p)) μ₀ :=
      continuous_snd.snd.aestronglyMeasurable.prodMk
        ((hgrad_cont.comp continuous_snd.fst).neg.aestronglyMeasurable.add
          (hρ_cont.measurable.inv.aestronglyMeasurable.smul hF_i.aestronglyMeasurable))
    have h_pw : Set.piecewise {p : Z | ρ_ε p = 0} (fun _ => ((0 : V), (0 : V)))
          (fun p => (p.2.2, -(gradient U p.2.1) + (ρ_ε p)⁻¹ • F_ε p)) = b_ε := by
      funext p
      by_cases h : ρ_ε p = 0 <;> simp [b_ε, Set.piecewise, h]
    exact aestronglyMeasurable_const.prodMk
      (h_pw ▸ aestronglyMeasurable_const.piecewise hs_m.nullMeasurableSet h_nz.restrict)
  have hb_int_occ : Integrable (fun p : Z => ((1 : ℝ), b_ε p)) (occupationMeasure hT ν_ε) := by
    rw [hocc_wd]
    refine ⟨hb_aem.mono_ac (withDensity_absolutelyContinuous _ _), ?_⟩
    change (∫⁻ p : Z, ‖((1 : ℝ), b_ε p)‖ₑ ∂(μ₀.withDensity fun p => ENNReal.ofReal (ρ_ε p))) < ⊤
    rw [lintegral_withDensity_eq_lintegral_mul₀
      (hρ_cont.measurable.aemeasurable.ennreal_ofReal) hb_aem.eNorm]
    refine lt_of_le_of_lt (lintegral_mono fun p => ?_) hJ_int.2
    change ENNReal.ofReal (ρ_ε p) * ‖((1 : ℝ), b_ε p)‖ₑ ≤ ‖J_ε p‖ₑ
    rw [← abs_of_nonneg (hρ_nn p), ← Real.eNorm_eq_ofReal_abs, ← eNorm_smul, hsmul_eq p]
  have hWeak_occ : HasWeakContinuityEquation Ω₀ (occupationMeasure hT ν_ε) b_ε := by
    change HasWeakDivergenceZero Ω₀ (occupationMeasure hT ν_ε) (fun p => ((1 : ℝ), b_ε p))
    rw [hocc_wd, hasWeakDivergenceZero_withDensity_ofReal_iff
      (hρ_cont.measurable.aemeasurable) (Eventually.of_forall hρ_nn)]
    have h_congr : (fun p => ρ_ε p • ((1 : ℝ), b_ε p)) = J_ε := funext hsmul_eq
    rw [h_congr]
    refine ⟨hJ_int.locallyIntegrable.locallyIntegrableOn Ω₀, fun ψ => ?_⟩
    have h_res : ∫ p in Ω₀, fderiv ℝ ψ p (J_ε p) ∂μ₀ =
        ∫ p in Ω₀, fderiv ℝ ψ p (J_ε p) := by
      rw [hμ₀_eq, Measure.restrict_restrict Ω₀.isOpen.measurableSet, inter_self]
    rw [h_res]
    exact hPDE.2 ψ
  let Φ_top : 𝓓((⊤ : Opens Z), ℝ) := TestFunction.monoCLM ℝ φ
  have hΦ_coe : (Φ_top : Z → ℝ) = (φ : Z → ℝ) := by
    ext p
    simp [Φ_top, TestFunction.monoCLM_apply]
  have h_end := (probabilityCurve_moving_test_integral_eq_sub_of_weakContinuityEquation
    hT ν_ε hb_int_occ.locallyIntegrable hWeak_occ Φ_top).2
    0 ⟨le_rfl, hT⟩ T ⟨hT, le_rfl⟩
  have h_occ_test : Integrable (fun p : Z => fderiv ℝ Φ_top p ((1 : ℝ), b_ε p))
      (occupationMeasure hT ν_ε) :=
    integrable_moving_test_fderiv_current_occupationMeasure hT ν_ε
      hb_int_occ.locallyIntegrable Φ_top
  have h_int_eq : (∫ p, fderiv ℝ φ p (J_ε p) ∂μ₀) =
      ∫ τ in (0 : ℝ)..T, ∫ z : P, fderiv ℝ Φ_top (τ, z) (1, b_ε (τ, z))
        ∂(probabilityCurveKernel hT ν_ε τ) := by
    rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo,
      ← integral_occupationMeasure hT ν_ε h_occ_test, hocc_wd,
      integral_withDensity_eq_integral_toReal_smul₀
        (hρ_cont.measurable.aemeasurable.ennreal_ofReal)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hρ_nn p), smul_eq_mul, hΦ_coe, ← hsmul_eq p, map_smul, smul_eq_mul]
  have h_lhs_eq : (∫ x : P, Φ_top (T, x) ∂(ν_ε ⟨T, ⟨hT, le_rfl⟩⟩ : Measure P)) -
      (∫ x : P, Φ_top (0, x) ∂(ν_ε ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P)) =
      (∫ z : P, φ (T, z) ∂(ν_ε ⟨T, ⟨hT, le_rfl⟩⟩ : Measure P)) -
        (∫ z : P, φ (0, z) ∂(ν_ε ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P)) := by
    simp only [hΦ_coe]
  change (∫ p, fderiv ℝ φ p (J_ε p) ∂μ₀) = _
  rw [h_int_eq, ← h_end, h_lhs_eq]

private theorem extended_cap_left_integral
    {R₁ δ₀ T : ℝ} (hδ₀ : 0 < δ₀) (hT : 0 ≤ T)
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U)
    (A : V → V)
    (hA_sm : ContDiff ℝ ∞ A)
    (hA_eq : ∀ x ∈ Metric.closedBall (0 : V) (R₁ + 2), A x = -(gradient U x))
    {Φ : ℝ × P → P} (hΦ_sm : ContDiff ℝ ∞ Φ)
    (hΦ_zero : ∀ z, Φ (0, z) = z)
    (hΦ_ode : ∀ t z, HasDerivAt (fun s => Φ (s, z)) ((Φ (t, z)).2, A (Φ (t, z)).1) t)
    (hΦ_grp : ∀ s t z, Φ (s + t, z) = Φ (s, Φ (t, z)))
    (hΦ_out : ∀ s ∈ Icc (-δ₀) δ₀, ∀ z ∉ Metric.closedBall (0 : P) (R₁ + 1),
      Φ (-s, z) ∉ Metric.closedBall (0 : P) R₁)
    (ν_ε : C(Icc 0 T, ProbabilityMeasure P)) (ρ_ε : Z → ℝ)
    (hρ_sm : ∀ t : ℝ, ContDiff ℝ ∞ (fun z : P => ρ_ε (t, z)))
    (hρ_nn : ∀ p, 0 ≤ ρ_ε p)
    (hρ_supp : ∀ t ∈ Icc 0 T, ∀ z ∉ Metric.closedBall (0 : P) R₁, ρ_ε (t, z) = 0)
    (hν_vol : ∀ t : Icc 0 T, (ν_ε t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ_ε (t.1, z))))
    (φ : 𝓓(⟨Ioo (-δ₀) (T + δ₀) ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩, ℝ)) :
    (∫ p, fderiv ℝ φ p (ρ_ε (0, Φ (-p.1, p.2)),
        (ρ_ε (0, Φ (-p.1, p.2)) • p.2.2, -(ρ_ε (0, Φ (-p.1, p.2)) • gradient U p.2.1)))
      ∂(((volume : Measure ℝ).restrict (Ioo (-δ₀) 0)).prod volume)) =
      ∫ z : P, φ (0, z) ∂(ν_ε ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P) := by
  have hc0 : HasCompactSupport (fun w : P => ρ_ε (0, w)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) R₁) fun w hw => by
      by_contra hnot
      exact hw (hρ_supp 0 ⟨le_rfl, hT⟩ w hnot)
  have h_end := flow_transport_endpoint_integral hA_sm.continuous hΦ_sm hΦ_zero hΦ_ode hΦ_grp
    ((hρ_sm 0).of_le (by simp)) hc0 (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
    (a := -δ₀) (c := 0) (by linarith) 0
  have h_left_zero : (∫ z : P, φ (-δ₀, z) * ρ_ε (0, Φ (-(-δ₀ - 0), z))) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    have hnot : (-δ₀, z) ∉ Ioo (-δ₀) (T + δ₀) ×ˢ (univ : Set P) := fun h => lt_irrefl _ h.1.1
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hnot (φ.tsupport_subset hm)), zero_mul]
    rfl
  have h_right_eq : (∫ z : P, φ (0, z) * ρ_ε (0, Φ (-(0 - 0), z))) =
      ∫ z : P, φ (0, z) ∂(ν_ε ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P) := by
    rw [hν_vol ⟨0, ⟨le_rfl, hT⟩⟩, integral_withDensity_eq_integral_toReal_smul₀
      ((hρ_sm 0).continuous.measurable.aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [sub_self, neg_zero, hΦ_zero, ENNReal.toReal_ofReal (hρ_nn (0, z)), smul_eq_mul, mul_comm]
  have h_fub : (∫ p : Z, fderiv ℝ φ p (ρ_ε (0, Φ (-p.1, p.2)),
        (ρ_ε (0, Φ (-p.1, p.2)) • p.2.2, -(ρ_ε (0, Φ (-p.1, p.2)) • gradient U p.2.1)))
      ∂(((volume : Measure ℝ).restrict (Ioo (-δ₀) 0)).prod volume)) =
      ∫ τ in Ioo (-δ₀) 0, ∫ z : P, ρ_ε (0, Φ (-(τ - 0), z)) * fderiv ℝ φ (τ, z) (1, (z.2, A z.1)) := by
    have h_integrable : Integrable (fun p : Z => fderiv ℝ φ p (ρ_ε (0, Φ (-p.1, p.2)),
        (ρ_ε (0, Φ (-p.1, p.2)) • p.2.2, -(ρ_ε (0, Φ (-p.1, p.2)) • gradient U p.2.1))))
        (((volume : Measure ℝ).restrict (Ioo (-δ₀) 0)).prod volume) := by
      have hgrad_cont : Continuous (gradient U) := (contDiff_gradient_of_smooth hU).continuous
      have hc_int : Continuous (fun p : Z => fderiv ℝ φ p (ρ_ε (0, Φ (-p.1, p.2)),
          (ρ_ε (0, Φ (-p.1, p.2)) • p.2.2, -(ρ_ε (0, Φ (-p.1, p.2)) • gradient U p.2.1)))) :=
        ((φ.contDiff.continuous_fderiv (by simp)).clm_apply
          ((hρ_sm 0).continuous.comp (hΦ_sm.continuous.comp (continuous_fst.neg.prodMk continuous_snd)) |>.prodMk
            (((hρ_sm 0).continuous.comp (hΦ_sm.continuous.comp
              (continuous_fst.neg.prodMk continuous_snd))).smul continuous_snd.snd |>.prodMk
              (((hρ_sm 0).continuous.comp (hΦ_sm.continuous.comp
                (continuous_fst.neg.prodMk continuous_snd))).smul
                (hgrad_cont.comp continuous_snd.fst) |>.neg))))
      have hK_c : IsCompact (Icc (-δ₀) 0 ×ˢ Metric.closedBall (0 : P) (R₁ + 1)) :=
        isCompact_Icc.prod (isCompact_closedBall (0 : P) (R₁ + 1))
      obtain ⟨M, hM⟩ := hK_c.bddAbove_image hc_int.norm.continuousOn
      let bnd : Z → ℝ := (Icc (-δ₀) 0 ×ˢ Metric.closedBall (0 : P) (R₁ + 1)).indicator (fun _ => max M 0)
      refine ((integrableOn_const (C := max M 0)
        (measure_prod_Icc_closedBall_lt_top (-δ₀) 0 (-δ₀) 0 (R₁ + 1)).ne).integrable_indicator
        (measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet)).mono'
        hc_int.aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
        with p hp
      by_cases hz : p.2 ∈ Metric.closedBall (0 : P) (R₁ + 1)
      · have hpK : p ∈ Icc (-δ₀) 0 ×ˢ Metric.closedBall (0 : P) (R₁ + 1) := ⟨Ioo_subset_Icc_self hp, hz⟩
        change _ ≤ (Icc (-δ₀) 0 ×ˢ Metric.closedBall (0 : P) (R₁ + 1)).indicator (fun _ => max M 0) p
        rw [Set.indicator_of_mem hpK]
        exact (hM ⟨p, hpK, rfl⟩).trans (le_max_left _ _)
      · have h0 : ρ_ε (0, Φ (-p.1, p.2)) = 0 :=
          hρ_supp 0 ⟨le_rfl, hT⟩ _ (hΦ_out p.1 ⟨hp.1.le, hp.2.le.trans hδ₀.le⟩ p.2 hz)
        simp only [h0, zero_smul, neg_zero]
        change ‖fderiv ℝ φ p (0 : Z)‖ ≤ bnd p
        rw [map_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) p
    rw [integral_prod _ h_integrable]
    refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun τ hτ => ?_)
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : z ∈ Metric.closedBall (0 : P) (R₁ + 1)
    · have hz1 : z.1 ∈ Metric.closedBall (0 : V) (R₁ + 2) := by
        rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
        exact ((norm_fst_le z).trans hz).trans (by linarith)
      have hvec : (ρ_ε (0, Φ (-τ, z)), (ρ_ε (0, Φ (-τ, z)) • z.2,
          -(ρ_ε (0, Φ (-τ, z)) • gradient U z.1))) =
          ρ_ε (0, Φ (-τ, z)) • ((1 : ℝ), (z.2, A z.1)) := by
        simp only [Prod.smul_mk, smul_eq_mul, mul_one, hA_eq z.1 hz1, smul_neg]
      rw [hvec, map_smul, smul_eq_mul, sub_zero]
    · have h0 : ρ_ε (0, Φ (-τ, z)) = 0 :=
        hρ_supp 0 ⟨le_rfl, hT⟩ _ (hΦ_out τ ⟨hτ.1.le, hτ.2.le.trans hδ₀.le⟩ z hz)
      simp only [sub_zero, h0, zero_smul, neg_zero, zero_mul]
      exact map_zero _
  rw [← h_fub, h_right_eq, h_left_zero, sub_zero] at h_end
  exact h_end.symm

private theorem extended_cap_right_integral
    {R₁ δ₀ T : ℝ} (hδ₀ : 0 < δ₀) (hT : 0 ≤ T)
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U)
    (A : V → V)
    (hA_sm : ContDiff ℝ ∞ A)
    (hA_eq : ∀ x ∈ Metric.closedBall (0 : V) (R₁ + 2), A x = -(gradient U x))
    {Φ : ℝ × P → P} (hΦ_sm : ContDiff ℝ ∞ Φ)
    (hΦ_zero : ∀ z, Φ (0, z) = z)
    (hΦ_ode : ∀ t z, HasDerivAt (fun s => Φ (s, z)) ((Φ (t, z)).2, A (Φ (t, z)).1) t)
    (hΦ_grp : ∀ s t z, Φ (s + t, z) = Φ (s, Φ (t, z)))
    (hΦ_out : ∀ s ∈ Icc (-δ₀) δ₀, ∀ z ∉ Metric.closedBall (0 : P) (R₁ + 1),
      Φ (-s, z) ∉ Metric.closedBall (0 : P) R₁)
    (ν_ε : C(Icc 0 T, ProbabilityMeasure P)) (ρ_ε : Z → ℝ)
    (hρ_sm : ∀ t : ℝ, ContDiff ℝ ∞ (fun z : P => ρ_ε (t, z)))
    (hρ_nn : ∀ p, 0 ≤ ρ_ε p)
    (hρ_supp : ∀ t ∈ Icc 0 T, ∀ z ∉ Metric.closedBall (0 : P) R₁, ρ_ε (t, z) = 0)
    (hν_vol : ∀ t : Icc 0 T, (ν_ε t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ_ε (t.1, z))))
    (φ : 𝓓(⟨Ioo (-δ₀) (T + δ₀) ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩, ℝ)) :
    (∫ p, fderiv ℝ φ p (ρ_ε (T, Φ (-(p.1 - T), p.2)),
        (ρ_ε (T, Φ (-(p.1 - T), p.2)) • p.2.2, -(ρ_ε (T, Φ (-(p.1 - T), p.2)) • gradient U p.2.1)))
      ∂(((volume : Measure ℝ).restrict (Ioo T (T + δ₀))).prod volume)) =
      -(∫ z : P, φ (T, z) ∂(ν_ε ⟨T, ⟨hT, le_rfl⟩⟩ : Measure P)) := by
  have hcT : HasCompactSupport (fun w : P => ρ_ε (T, w)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) R₁) fun w hw => by
      by_contra hnot
      exact hw (hρ_supp T ⟨hT, le_rfl⟩ w hnot)
  have h_end := flow_transport_endpoint_integral hA_sm.continuous hΦ_sm hΦ_zero hΦ_ode hΦ_grp
    ((hρ_sm T).of_le (by simp)) hcT (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
    (a := T) (c := T + δ₀) (by linarith) T
  have h_right_zero : (∫ z : P, φ (T + δ₀, z) * ρ_ε (T, Φ (-(T + δ₀ - T), z))) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    have hnot : (T + δ₀, z) ∉ Ioo (-δ₀) (T + δ₀) ×ˢ (univ : Set P) := fun h => lt_irrefl _ h.1.2
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hnot (φ.tsupport_subset hm)), zero_mul]
    rfl
  have h_left_eq : (∫ z : P, φ (T, z) * ρ_ε (T, Φ (-(T - T), z))) =
      ∫ z : P, φ (T, z) ∂(ν_ε ⟨T, ⟨hT, le_rfl⟩⟩ : Measure P) := by
    rw [hν_vol ⟨T, ⟨hT, le_rfl⟩⟩, integral_withDensity_eq_integral_toReal_smul₀
      ((hρ_sm T).continuous.measurable.aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [sub_self, neg_zero, hΦ_zero, ENNReal.toReal_ofReal (hρ_nn (T, z)), smul_eq_mul, mul_comm]
  have h_fub : (∫ p : Z, fderiv ℝ φ p (ρ_ε (T, Φ (-(p.1 - T), p.2)),
        (ρ_ε (T, Φ (-(p.1 - T), p.2)) • p.2.2, -(ρ_ε (T, Φ (-(p.1 - T), p.2)) • gradient U p.2.1)))
      ∂(((volume : Measure ℝ).restrict (Ioo T (T + δ₀))).prod volume)) =
      ∫ τ in Ioo T (T + δ₀), ∫ z : P, ρ_ε (T, Φ (-(τ - T), z)) * fderiv ℝ φ (τ, z) (1, (z.2, A z.1)) := by
    have h_integrable : Integrable (fun p : Z => fderiv ℝ φ p (ρ_ε (T, Φ (-(p.1 - T), p.2)),
        (ρ_ε (T, Φ (-(p.1 - T), p.2)) • p.2.2, -(ρ_ε (T, Φ (-(p.1 - T), p.2)) • gradient U p.2.1))))
        (((volume : Measure ℝ).restrict (Ioo T (T + δ₀))).prod volume) := by
      have hgrad_cont : Continuous (gradient U) := (contDiff_gradient_of_smooth hU).continuous
      have hc_int : Continuous (fun p : Z => fderiv ℝ φ p (ρ_ε (T, Φ (-(p.1 - T), p.2)),
          (ρ_ε (T, Φ (-(p.1 - T), p.2)) • p.2.2, -(ρ_ε (T, Φ (-(p.1 - T), p.2)) • gradient U p.2.1)))) :=
        ((φ.contDiff.continuous_fderiv (by simp)).clm_apply
          ((hρ_sm T).continuous.comp (hΦ_sm.continuous.comp
            ((continuous_fst.sub continuous_const).neg.prodMk continuous_snd)) |>.prodMk
            (((hρ_sm T).continuous.comp (hΦ_sm.continuous.comp
              ((continuous_fst.sub continuous_const).neg.prodMk continuous_snd))).smul
              continuous_snd.snd |>.prodMk
              (((hρ_sm T).continuous.comp (hΦ_sm.continuous.comp
                ((continuous_fst.sub continuous_const).neg.prodMk continuous_snd))).smul
                (hgrad_cont.comp continuous_snd.fst) |>.neg))))
      have hK_c : IsCompact (Icc T (T + δ₀) ×ˢ Metric.closedBall (0 : P) (R₁ + 1)) :=
        isCompact_Icc.prod (isCompact_closedBall (0 : P) (R₁ + 1))
      obtain ⟨M, hM⟩ := hK_c.bddAbove_image hc_int.norm.continuousOn
      let bnd : Z → ℝ := (Icc T (T + δ₀) ×ˢ Metric.closedBall (0 : P) (R₁ + 1)).indicator (fun _ => max M 0)
      refine ((integrableOn_const (C := max M 0)
        (measure_prod_Icc_closedBall_lt_top T (T + δ₀) T (T + δ₀) (R₁ + 1)).ne).integrable_indicator
        (measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet)).mono'
        hc_int.aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
        with p hp
      by_cases hz : p.2 ∈ Metric.closedBall (0 : P) (R₁ + 1)
      · have hpK : p ∈ Icc T (T + δ₀) ×ˢ Metric.closedBall (0 : P) (R₁ + 1) := ⟨Ioo_subset_Icc_self hp, hz⟩
        change _ ≤ (Icc T (T + δ₀) ×ˢ Metric.closedBall (0 : P) (R₁ + 1)).indicator (fun _ => max M 0) p
        rw [Set.indicator_of_mem hpK]
        exact (hM ⟨p, hpK, rfl⟩).trans (le_max_left _ _)
      · have h0 : ρ_ε (T, Φ (-(p.1 - T), p.2)) = 0 :=
          hρ_supp T ⟨hT, le_rfl⟩ _ (hΦ_out (p.1 - T) ⟨by linarith [hp.1, hδ₀.le], by linarith [hp.2]⟩ p.2 hz)
        simp only [h0, zero_smul, neg_zero]
        change ‖fderiv ℝ φ p (0 : Z)‖ ≤ bnd p
        rw [map_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) p
    rw [integral_prod _ h_integrable]
    refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun τ hτ => ?_)
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : z ∈ Metric.closedBall (0 : P) (R₁ + 1)
    · have hz1 : z.1 ∈ Metric.closedBall (0 : V) (R₁ + 2) := by
        rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
        exact ((norm_fst_le z).trans hz).trans (by linarith)
      have hvec : (ρ_ε (T, Φ (-(τ - T), z)), (ρ_ε (T, Φ (-(τ - T), z)) • z.2,
          -(ρ_ε (T, Φ (-(τ - T), z)) • gradient U z.1))) =
          ρ_ε (T, Φ (-(τ - T), z)) • ((1 : ℝ), (z.2, A z.1)) := by
        simp only [Prod.smul_mk, smul_eq_mul, mul_one, hA_eq z.1 hz1, smul_neg]
      rw [hvec, map_smul, smul_eq_mul]
    · have h0 : ρ_ε (T, Φ (-(τ - T), z)) = 0 :=
        hρ_supp T ⟨hT, le_rfl⟩ _ (hΦ_out (τ - T) ⟨by linarith [hτ.1, hδ₀.le], by linarith [hτ.2]⟩ z hz)
      simp only [h0, zero_smul, neg_zero, zero_mul]
      exact map_zero _
  rw [← h_fub, h_left_eq, h_right_zero, zero_sub] at h_end
  exact h_end.symm

private theorem extended_weak_pde
    {T R₁ δ₀ : ℝ} (hT : 0 ≤ T) (hδ₀ : 0 < δ₀)
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U)
    (A : V → V) (hA_sm : ContDiff ℝ ∞ A)
    (hA_eq : ∀ x ∈ Metric.closedBall (0 : V) (R₁ + 2), A x = -(gradient U x))
    {Φ : ℝ × P → P} (hΦ_sm : ContDiff ℝ ∞ Φ)
    (hΦ_zero : ∀ z, Φ (0, z) = z)
    (hΦ_ode : ∀ t z, HasDerivAt (fun s => Φ (s, z)) ((Φ (t, z)).2, A (Φ (t, z)).1) t)
    (hΦ_grp : ∀ s t z, Φ (s + t, z) = Φ (s, Φ (t, z)))
    (hΦ_out : ∀ s ∈ Icc (-δ₀) δ₀, ∀ z ∉ Metric.closedBall (0 : P) (R₁ + 1),
      Φ (-s, z) ∉ Metric.closedBall (0 : P) R₁)
    (ν_ε : C(Icc 0 T, ProbabilityMeasure P)) (ρ_ε : Z → ℝ) (F_ε : Z → V)
    (hρ_cont : Continuous ρ_ε)
    (hρ_sm : ∀ t : ℝ, ContDiff ℝ ∞ (fun z : P => ρ_ε (t, z)))
    (hρ_nn : ∀ p, 0 ≤ ρ_ε p)
    (hρ_mass : ∀ t : ℝ, (∫ z : P, ρ_ε (t, z)) = 1)
    (hρ_supp : ∀ t ∈ Icc 0 T, ∀ z ∉ Metric.closedBall (0 : P) R₁, ρ_ε (t, z) = 0)
    (hν_vol : ∀ t : Icc 0 T, (ν_ε t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ_ε (t.1, z))))
    (hF_vac : ∀ p, ρ_ε p = 0 → F_ε p = 0)
    (hPDE : HasWeakDivergenceZero ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun p => (ρ_ε p, (ρ_ε p • p.2.2, -(ρ_ε p • gradient U p.2.1) + F_ε p))))
    (hF_i : Integrable F_ε (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume)) :
    let ρ_ext := extendedDensity T Φ ρ_ε
    let F_ext := extendedField T F_ε
    let J_ext := extendedCurrent U ρ_ext F_ext
    Continuous ρ_ext ∧ (∀ p, 0 ≤ ρ_ext p) ∧
      (∀ τ ∈ Icc (-δ₀) (T + δ₀), ∀ z ∉ Metric.closedBall (0 : P) (R₁ + 1), ρ_ext (τ, z) = 0) ∧
      (∀ τ ∈ Icc (-δ₀) (T + δ₀), (∫ z : P, ρ_ext (τ, z)) = 1) ∧
      Integrable J_ext (((volume : Measure ℝ).restrict (Ioo (-δ₀) (T + δ₀))).prod volume) ∧
      HasWeakDivergenceZero ⟨Ioo (-δ₀) (T + δ₀) ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
        volume J_ext := by
  intro ρ_ext F_ext J_ext
  have hρ_props := extendedDensity_props hT hA_sm.continuous hΦ_sm hΦ_zero hΦ_ode hΦ_grp
    hδ₀ hΦ_out ρ_ε hρ_cont hρ_sm hρ_nn hρ_mass hρ_supp
  let Ω_ext : Opens Z := ⟨Ioo (-δ₀) (T + δ₀) ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
  let μ_ext : Measure Z := ((volume : Measure ℝ).restrict (Ioo (-δ₀) (T + δ₀))).prod volume
  have hμ_ext_eq : μ_ext = (volume : Measure Z).restrict Ω_ext :=
    prod_volume_restrict_Ioo (-δ₀) (T + δ₀)
  have hJ_int : Integrable J_ext μ_ext := by
    have hK : IsCompact (Icc (-δ₀) (T + δ₀) ×ˢ Metric.closedBall (0 : P) (R₁ + 1)) :=
      isCompact_Icc.prod (isCompact_closedBall (0 : P) (R₁ + 1))
    have hgrad_cont : Continuous (gradient U) := (contDiff_gradient_of_smooth hU).continuous
    have hJ0_cont : Continuous (fun p : Z => (ρ_ext p, (ρ_ext p • p.2.2, -(ρ_ext p • gradient U p.2.1)))) :=
      hρ_props.1.prodMk ((hρ_props.1.smul continuous_snd.snd).prodMk
        ((hρ_props.1.smul (hgrad_cont.comp continuous_snd.fst)).neg))
    obtain ⟨M, hM⟩ := hK.bddAbove_image hJ0_cont.norm.continuousOn
    let bnd : Z → ℝ := (Icc (-δ₀) (T + δ₀) ×ˢ Metric.closedBall (0 : P) (R₁ + 1)).indicator (fun _ => max M 0)
    have hJ0_i : Integrable (fun p : Z => (ρ_ext p, (ρ_ext p • p.2.2, -(ρ_ext p • gradient U p.2.1)))) μ_ext := by
      refine ((integrableOn_const (C := max M 0)
        (measure_prod_Icc_closedBall_lt_top (-δ₀) (T + δ₀) (-δ₀) (T + δ₀) (R₁ + 1)).ne).integrable_indicator
        (measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet)).mono'
        hJ0_cont.aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
        with p hp
      by_cases hz : p.2 ∈ Metric.closedBall (0 : P) (R₁ + 1)
      · have hpK : p ∈ Icc (-δ₀) (T + δ₀) ×ˢ Metric.closedBall (0 : P) (R₁ + 1) := ⟨Ioo_subset_Icc_self hp, hz⟩
        change _ ≤ (Icc (-δ₀) (T + δ₀) ×ˢ Metric.closedBall (0 : P) (R₁ + 1)).indicator
          (fun _ => max M 0) p
        rw [Set.indicator_of_mem hpK]
        exact (hM ⟨p, hpK, rfl⟩).trans (le_max_left _ _)
      · have h0 : ρ_ext p = 0 := hρ_props.2.2.1 p.1 (Ioo_subset_Icc_self hp) p.2 hz
        simp only [h0, zero_smul, neg_zero]
        change ‖(0 : Z)‖ ≤ bnd p
        rw [norm_zero]
        exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) p
    have hF_ext_i : Integrable F_ext μ_ext := by
      have h_ind_eq : F_ext = (Ioo 0 T ×ˢ (univ : Set P)).indicator F_ε := by
        ext p; simp [F_ext, extendedField, Set.indicator_apply]
      have h_sub : Ioo 0 T ⊆ Ioo (-δ₀) (T + δ₀) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hμ₀_le : ((volume : Measure ℝ).restrict (Ioo 0 T)).prod (volume : Measure P) =
          μ_ext.restrict (Ioo 0 T ×ˢ (univ : Set P)) := by
        change ((volume : Measure ℝ).restrict (Ioo 0 T)).prod (volume : Measure P) =
          (((volume : Measure ℝ).restrict (Ioo (-δ₀) (T + δ₀))).prod (volume : Measure P)).restrict
            (Ioo 0 T ×ˢ (univ : Set P))
        rw [← Measure.prod_restrict, Measure.restrict_univ,
          Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr h_sub]
      rw [h_ind_eq]
      have hF_on : IntegrableOn F_ε (Ioo 0 T ×ˢ (univ : Set P)) μ_ext := by
        rw [IntegrableOn, ← hμ₀_le]
        exact hF_i
      exact IntegrableOn.integrable_indicator hF_on (measurableSet_Ioo.prod MeasurableSet.univ)
    have hF_pad : Integrable (fun p : Z => ((0 : ℝ), ((0 : V), F_ext p))) μ_ext :=
      (integrable_zero _ _ _).prodMk ((integrable_zero _ _ _).prodMk hF_ext_i)
    have hJ' : (fun p : Z => (ρ_ext p, (ρ_ext p • p.2.2, -(ρ_ext p • gradient U p.2.1))) +
        ((0 : ℝ), ((0 : V), F_ext p))) = J_ext := by
      ext p <;> simp [J_ext, extendedCurrent]
    exact hJ' ▸ (hJ0_i.fun_add hF_pad)
  have hJ_loc : LocallyIntegrableOn J_ext Ω_ext volume := by
    rw [locallyIntegrableOn_iff Ω_ext.isOpen.isLocallyClosed]
    intro K hKΩ _
    exact hJ_int.mono_measure (by rw [hμ_ext_eq]; exact Measure.restrict_mono hKΩ le_rfl)
  refine ⟨hρ_props.1, hρ_props.2.1, hρ_props.2.2.1, hρ_props.2.2.2, hJ_int, ?_⟩
  refine ⟨hJ_loc, fun φ => ?_⟩
  · have h_split : μ_ext = (((volume : Measure ℝ).restrict (Ioo (-δ₀) 0)).prod volume) +
        ((((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume) +
          (((volume : Measure ℝ).restrict (Ioo T (T + δ₀))).prod volume)) := by
      dsimp only [μ_ext]
      rw [restrict_Ioo_split (b := (0 : ℝ)) (by linarith) (by linarith),
        restrict_Ioo_split (b := T) hT (by linarith), Measure.add_prod, Measure.add_prod]
    let g : Z → ℝ := fun p => fderiv ℝ φ p (J_ext p)
    have hg_ext_i : Integrable g μ_ext := by
      let ψ : 𝓓(Ω_ext, Z →L[ℝ] ℝ) := TestFunction.fderivCLM ℝ ⊤ ⊤ φ
      have hψ (p : Z) : ψ p = fderiv ℝ φ p := by
        rw [TestFunction.fderivCLM_apply_of_le φ (by simp)]
      have hi := ψ.integrable_bilin (ContinuousLinearMap.id ℝ (Z →L[ℝ] ℝ)) hJ_loc
      refine (hi.mono_measure (by rw [hμ_ext_eq]; exact Measure.restrict_le_self)).congr
        (Eventually.of_forall fun p => ?_)
      dsimp only [g]
      rw [ContinuousLinearMap.id_apply, hψ]
    have hg_L_i : Integrable g (((volume : Measure ℝ).restrict (Ioo (-δ₀) 0)).prod volume) :=
      hg_ext_i.mono_measure (by rw [h_split]; exact Measure.le_add_right le_rfl)
    have hg_MR_i : Integrable g ((((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume) +
        (((volume : Measure ℝ).restrict (Ioo T (T + δ₀))).prod volume)) :=
      hg_ext_i.mono_measure (by rw [h_split]; exact Measure.le_add_left le_rfl)
    have hg_M_i : Integrable g (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume) :=
      hg_MR_i.mono_measure (Measure.le_add_right le_rfl)
    have hg_R_i : Integrable g (((volume : Measure ℝ).restrict (Ioo T (T + δ₀))).prod volume) :=
      hg_MR_i.mono_measure (Measure.le_add_left le_rfl)
    have h_res_eq : (∫ p in Ω_ext, g p) = ∫ p, g p ∂μ_ext := by rw [hμ_ext_eq]
    rw [h_res_eq, h_split, integral_add_measure hg_L_i hg_MR_i,
      integral_add_measure hg_M_i hg_R_i]
    have hL : (∫ p, g p ∂(((volume : Measure ℝ).restrict (Ioo (-δ₀) 0)).prod volume)) =
        ∫ z : P, φ (0, z) ∂(ν_ε ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P) := by
      have hc : (∫ p, g p ∂(((volume : Measure ℝ).restrict (Ioo (-δ₀) 0)).prod volume)) =
          ∫ p, fderiv ℝ φ p (ρ_ε (0, Φ (-p.1, p.2)),
            (ρ_ε (0, Φ (-p.1, p.2)) • p.2.2, -(ρ_ε (0, Φ (-p.1, p.2)) • gradient U p.2.1)))
          ∂(((volume : Measure ℝ).restrict (Ioo (-δ₀) 0)).prod volume) := by
        refine integral_congr_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
          with p hp
        have hF0 : F_ext p = 0 := by simp [F_ext, extendedField, hp.2.not_gt]
        have hρ0 : ρ_ext p = ρ_ε (0, Φ (-p.1, p.2)) := by simp [ρ_ext, extendedDensity, hp.2]
        simp [g, J_ext, extendedCurrent, hF0, hρ0]
      rw [hc]
      exact extended_cap_left_integral hδ₀ hT hU A hA_sm hA_eq hΦ_sm hΦ_zero hΦ_ode hΦ_grp
        hΦ_out ν_ε ρ_ε hρ_sm hρ_nn hρ_supp hν_vol φ
    have hM : (∫ p, g p ∂(((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume)) =
        (∫ z : P, φ (T, z) ∂(ν_ε ⟨T, ⟨hT, le_rfl⟩⟩ : Measure P)) -
          (∫ z : P, φ (0, z) ∂(ν_ε ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P)) := by
      have hc : (∫ p, g p ∂(((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume)) =
          ∫ p, fderiv ℝ φ p (ρ_ε p, (ρ_ε p • p.2.2, -(ρ_ε p • gradient U p.2.1) + F_ε p))
          ∂(((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume) := by
        refine integral_congr_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
          with p hp
        have hF0 : F_ext p = F_ε p := by simp [F_ext, extendedField, hp]
        have hρ0 : ρ_ext p = ρ_ε p := by
          simp [ρ_ext, extendedDensity, not_lt.mpr hp.1.le, hp.2.le]
        simp [g, J_ext, extendedCurrent, hF0, hρ0]
      rw [hc]
      exact extended_interior_weak_integral hT hU ν_ε ρ_ε F_ε hρ_cont hρ_nn hρ_supp hν_vol hF_vac hPDE hF_i φ
    have hR : (∫ p, g p ∂(((volume : Measure ℝ).restrict (Ioo T (T + δ₀))).prod volume)) =
        -(∫ z : P, φ (T, z) ∂(ν_ε ⟨T, ⟨hT, le_rfl⟩⟩ : Measure P)) := by
      have hc : (∫ p, g p ∂(((volume : Measure ℝ).restrict (Ioo T (T + δ₀))).prod volume)) =
          ∫ p, fderiv ℝ φ p (ρ_ε (T, Φ (-(p.1 - T), p.2)),
            (ρ_ε (T, Φ (-(p.1 - T), p.2)) • p.2.2, -(ρ_ε (T, Φ (-(p.1 - T), p.2)) • gradient U p.2.1)))
          ∂(((volume : Measure ℝ).restrict (Ioo T (T + δ₀))).prod volume) := by
        refine integral_congr_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
          with p hp
        have hF0 : F_ext p = 0 := by simp [F_ext, extendedField, hp.1.not_gt]
        have hρ0 : ρ_ext p = ρ_ε (T, Φ (-(p.1 - T), p.2)) := by
          simp [ρ_ext, extendedDensity, show ¬p.1 < 0 by linarith [hp.1], not_le.mpr hp.1]
        simp [g, J_ext, extendedCurrent, hF0, hρ0]
      rw [hc]
      exact extended_cap_right_integral hδ₀ hT hU A hA_sm hA_eq hΦ_sm hΦ_zero hΦ_ode hΦ_grp
        hΦ_out ν_ε ρ_ε hρ_sm hρ_nn hρ_supp hν_vol φ
    rw [hL, hM, hR]
    ring

end ExtendedWeakPDE

section TimeMollification

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

local instance {d : ℕ} :
    (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

local instance {d : ℕ} :
    (volume : Measure (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod (α := ℝ) (β := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))]
  have : (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  infer_instance

private noncomputable def timeMollifyDensity (k_t : ℝ → ℝ) (δ₀ T : ℝ) (ρ_ext : Z → ℝ) : Z → ℝ :=
  fun p => ∫ τ in Ioo (-δ₀) (T + δ₀), k_t (p.1 - τ) * ρ_ext (τ, p.2)

private noncomputable def timeMollifyField (k_t : ℝ → ℝ) (T : ℝ) (F_ε : Z → V) : Z → V :=
  fun p => ∫ τ in Ioo 0 T, k_t (p.1 - τ) • F_ε (τ, p.2)

private theorem time_mollify_density_smoothness
    {T R δ₀ : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) (hδ₀ : 0 < δ₀)
    {k_t : ℝ → ℝ} (hkt : ContDiff ℝ ∞ k_t)
    {k_p : P → ℝ} (hkp : ContDiff ℝ ∞ k_p)
    {Φ : ℝ × P → P} (hΦ_sm : ContDiff ℝ ∞ Φ)
    (νR : C(Icc 0 T, ProbabilityMeasure P))
    (hνR_supp : ∀ t : Icc 0 T, (νR t : Measure P) (Metric.closedBall (0 : P) R)ᶜ = 0)
    (ρ_ε : Z → ℝ)
    (hρ_sm : ∀ t : ℝ, ContDiff ℝ ∞ (fun z : P => ρ_ε (t, z)))
    (hρ_conv_kern : ∀ t ∈ Ioo 0 T, ∀ z : P, ρ_ε (t, z) =
      ∫ y, k_p (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) ∂(probabilityCurveKernel hT νR t))
    (hρ_ext_cont : Continuous (extendedDensity T Φ ρ_ε)) :
    ContDiff ℝ ∞ (timeMollifyDensity k_t δ₀ T (extendedDensity T Φ ρ_ε)) := by
  let ρ_ext := extendedDensity T Φ ρ_ε
  have hI_L : ContDiff ℝ ∞ (fun p : Z =>
      ∫ τ in Ioo (-δ₀) 0, k_t (p.1 - τ) * ρ_ε (0, Φ (-τ, p.2))) := by
    let Φ_L : Z → ℝ → ℝ := fun p τ => k_t (p.1 - τ) * ρ_ε (0, Φ (-τ, p.2))
    have hΦL_sm : ContDiff ℝ ∞ Φ_L.uncurry :=
      (hkt.comp (contDiff_fst.fst.sub contDiff_snd)).mul
        ((hρ_sm 0).comp (hΦ_sm.comp (contDiff_snd.neg.prodMk contDiff_fst.snd)))
    have hμL : ((volume : Measure ℝ).restrict (Ioo (-δ₀) 0)) (Icc (-δ₀) 0) ≠ ⊤ := by
      rw [Measure.restrict_apply measurableSet_Icc]
      exact ((measure_mono inter_subset_left).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
    have h_param := hΦL_sm.parametric_integral isCompact_Icc Subset.rfl hμL
      (μ := (volume : Measure ℝ).restrict (Ioo (-δ₀) 0))
    suffices h_eq : (fun p : Z => ∫ τ in Ioo (-δ₀) 0, k_t (p.1 - τ) * ρ_ε (0, Φ (-τ, p.2))) =
        (fun p : Z => ∫ τ in Icc (-δ₀) 0, Φ_L p τ ∂(volume.restrict (Ioo (-δ₀) 0))) by
      rw [h_eq]; exact h_param
    funext p
    rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_right.mpr Ioo_subset_Icc_self]
  have hI_R : ContDiff ℝ ∞ (fun p : Z =>
      ∫ τ in Ioo T (T + δ₀), k_t (p.1 - τ) * ρ_ε (T, Φ (-(τ - T), p.2))) := by
    let Φ_R : Z → ℝ → ℝ := fun p τ => k_t (p.1 - τ) * ρ_ε (T, Φ (-(τ - T), p.2))
    have hΦR_sm : ContDiff ℝ ∞ Φ_R.uncurry :=
      (hkt.comp (contDiff_fst.fst.sub contDiff_snd)).mul
        ((hρ_sm T).comp (hΦ_sm.comp
          (((contDiff_snd.sub contDiff_const).neg).prodMk contDiff_fst.snd)))
    have hμR : ((volume : Measure ℝ).restrict (Ioo T (T + δ₀))) (Icc T (T + δ₀)) ≠ ⊤ := by
      rw [Measure.restrict_apply measurableSet_Icc]
      exact ((measure_mono inter_subset_left).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
    have h_param := hΦR_sm.parametric_integral isCompact_Icc Subset.rfl hμR
      (μ := (volume : Measure ℝ).restrict (Ioo T (T + δ₀)))
    suffices h_eq : (fun p : Z => ∫ τ in Ioo T (T + δ₀), k_t (p.1 - τ) * ρ_ε (T, Φ (-(τ - T), p.2))) =
        (fun p : Z => ∫ τ in Icc T (T + δ₀), Φ_R p τ ∂(volume.restrict (Ioo T (T + δ₀)))) by
      rw [h_eq]; exact h_param
    funext p
    rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_right.mpr Ioo_subset_Icc_self]
  have hI_M : ContDiff ℝ ∞ (fun p : Z =>
      ∫ τ in Ioo 0 T, k_t (p.1 - τ) * ρ_ε (τ, p.2)) := by
    have h_dens := contDiff_galilean_time_mollify_density hT hR νR hνR_supp hkt hkp
    suffices h_eq : (fun p : Z => ∫ τ in Ioo 0 T, k_t (p.1 - τ) * ρ_ε (τ, p.2)) =
        (fun p : Z => ∫ τ in Ioo 0 T, k_t (p.1 - τ) *
          ∫ y, k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) ∂(probabilityCurveKernel hT νR τ)) by
      rw [h_eq]; exact h_dens
    funext p
    refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun τ hτ => ?_)
    rw [hρ_conv_kern τ hτ p.2]
  suffices h_eq : timeMollifyDensity k_t δ₀ T ρ_ext = fun p : Z =>
      (∫ τ in Ioo (-δ₀) 0, k_t (p.1 - τ) * ρ_ε (0, Φ (-τ, p.2))) +
      ((∫ τ in Ioo 0 T, k_t (p.1 - τ) * ρ_ε (τ, p.2)) +
        (∫ τ in Ioo T (T + δ₀), k_t (p.1 - τ) * ρ_ε (T, Φ (-(τ - T), p.2)))) by
    rw [h_eq]
    exact hI_L.add (hI_M.add hI_R)
  funext p
  dsimp only [timeMollifyDensity]
  have h_split : (volume : Measure ℝ).restrict (Ioo (-δ₀) (T + δ₀)) =
      volume.restrict (Ioo (-δ₀) 0) + (volume.restrict (Ioo 0 T) + volume.restrict (Ioo T (T + δ₀))) := by
    rw [restrict_Ioo_split (b := (0 : ℝ)) (by linarith) (by linarith),
      restrict_Ioo_split (b := T) hT (by linarith)]
  have h_cont_τ : Continuous (fun τ : ℝ => k_t (p.1 - τ) * ρ_ext (τ, p.2)) :=
    (hkt.continuous.comp (continuous_const.sub continuous_id)).mul
      (hρ_ext_cont.comp (continuous_id.prodMk continuous_const))
  have h_int_full : Integrable (fun τ : ℝ => k_t (p.1 - τ) * ρ_ext (τ, p.2))
      (volume.restrict (Ioo (-δ₀) (T + δ₀))) :=
    (h_cont_τ.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have h_int_L : Integrable (fun τ : ℝ => k_t (p.1 - τ) * ρ_ext (τ, p.2)) (volume.restrict (Ioo (-δ₀) 0)) :=
    h_int_full.mono_measure (by rw [h_split]; exact Measure.le_add_right le_rfl)
  have h_int_MR : Integrable (fun τ : ℝ => k_t (p.1 - τ) * ρ_ext (τ, p.2))
      (volume.restrict (Ioo 0 T) + volume.restrict (Ioo T (T + δ₀))) :=
    h_int_full.mono_measure (by rw [h_split]; exact Measure.le_add_left le_rfl)
  have h_int_M : Integrable (fun τ : ℝ => k_t (p.1 - τ) * ρ_ext (τ, p.2)) (volume.restrict (Ioo 0 T)) :=
    h_int_MR.mono_measure (Measure.le_add_right le_rfl)
  have h_int_R : Integrable (fun τ : ℝ => k_t (p.1 - τ) * ρ_ext (τ, p.2)) (volume.restrict (Ioo T (T + δ₀))) :=
    h_int_MR.mono_measure (Measure.le_add_left le_rfl)
  rw [h_split, integral_add_measure h_int_L h_int_MR, integral_add_measure h_int_M h_int_R]
  congr 1
  · refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun τ hτ => ?_)
    simp [ρ_ext, extendedDensity, hτ.2]
  · congr 1
    · refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun τ hτ => ?_)
      simp [ρ_ext, extendedDensity, not_lt.mpr hτ.1.le, hτ.2.le]
    · refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun τ hτ => ?_)
      simp [ρ_ext, extendedDensity, show ¬τ < 0 by linarith [hτ.1], not_le.mpr hτ.1]

private theorem time_mollify_field_integrableOn
    {T R : ℝ} (_hT : 0 ≤ T) (_hR : 0 ≤ R)
    {k_t : ℝ → ℝ} (hkt : ContDiff ℝ ∞ k_t)
    {k_p : P → ℝ} (hkp : ContDiff ℝ ∞ k_p)
    {G : Z → V}
    (hGi : Integrable G (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume))
    (hGs : ∀ q : Z, q.2 ∉ Metric.closedBall (0 : P) R → G q = 0)
    (p : Z) :
    IntegrableOn (fun τ : ℝ => k_t (p.1 - τ) • ∫ y in Metric.closedBall (0 : P) R,
      k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) • G (τ, y)) (Ioo 0 T) := by
  have hK_t : IsCompact (Icc 0 T) := isCompact_Icc
  obtain ⟨M_t, hM_t⟩ := hK_t.bddAbove_image
    ((hkt.continuous.comp (continuous_const.sub continuous_id)).norm.continuousOn)
  let K_kp : Set P := (fun q : ℝ × P =>
    (p.2.1 - q.2.1 - q.1 • (p.2.2 - q.2.2), p.2.2 - q.2.2)) ''
      (Icc 0 T ×ˢ Metric.closedBall (0 : P) R)
  have hK_kp : IsCompact K_kp :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : P) R)).image
      (((continuous_const.sub continuous_snd.fst).sub
        (continuous_fst.smul (continuous_const.sub continuous_snd.snd))).prodMk
        (continuous_const.sub continuous_snd.snd))
  obtain ⟨M_p, hM_p⟩ := hK_kp.bddAbove_image hkp.continuous.norm.continuousOn
  have h_inner_i : Integrable (fun τ : ℝ => ∫ y : P, ‖G (τ, y)‖) (volume.restrict (Ioo 0 T)) :=
    hGi.norm.integral_prod_left
  have h_meas : AEStronglyMeasurable (fun τ : ℝ => k_t (p.1 - τ) •
      ∫ y in Metric.closedBall (0 : P) R,
        k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) • G (τ, y))
      (volume.restrict (Ioo 0 T)) := by
    have h_prod_m : AEStronglyMeasurable (fun q : ℝ × P =>
        k_p (p.2.1 - q.2.1 - q.1 • (p.2.2 - q.2.2), p.2.2 - q.2.2) • G q)
        (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume) := by
      have h_c : Continuous (fun q : ℝ × P =>
          k_p (p.2.1 - q.2.1 - q.1 • (p.2.2 - q.2.2), p.2.2 - q.2.2)) :=
        hkp.continuous.comp (((continuous_const.sub continuous_snd.fst).sub
          (continuous_fst.smul (continuous_const.sub continuous_snd.snd))).prodMk
          (continuous_const.sub continuous_snd.snd))
      exact h_c.aestronglyMeasurable.smul hGi.aestronglyMeasurable
    have h_eq_y (τ : ℝ) : (∫ y in Metric.closedBall (0 : P) R,
        k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) • G (τ, y)) =
        ∫ y : P, k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) • G (τ, y) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hGs (τ, y) hy, smul_zero]
    simp_rw [h_eq_y]
    exact (hkt.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
      h_prod_m.integral_prod_right'
  refine (h_inner_i.const_mul (max M_t 0 * max M_p 0)).mono' h_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ((integrable_prod_iff hGi.aestronglyMeasurable).mp hGi).1] with τ hτ h_i_τ
  have hmt : ‖k_t (p.1 - τ)‖ ≤ max M_t 0 :=
    (hM_t ⟨τ, Ioo_subset_Icc_self hτ, rfl⟩).trans (le_max_left _ _)
  have hnorm_y : ‖∫ y in Metric.closedBall (0 : P) R,
      k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) • G (τ, y)‖ ≤
      max M_p 0 * ∫ y : P, ‖G (τ, y)‖ := by
    have hy_set_eq : (∫ y in Metric.closedBall (0 : P) R,
        k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) • G (τ, y)) =
        ∫ y : P, k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) • G (τ, y) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hGs (τ, y) hy, smul_zero]
    rw [hy_set_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (h_i_τ.norm.const_mul _) (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Metric.closedBall (0 : P) R
    · have hmp : ‖k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2)‖ ≤ max M_p 0 :=
        (hM_p ⟨_, ⟨(τ, y), ⟨Ioo_subset_Icc_self hτ, hy⟩, rfl⟩, rfl⟩).trans (le_max_left _ _)
      dsimp only
      rw [norm_smul]
      exact mul_le_mul hmp le_rfl (norm_nonneg _) (le_max_right _ _)
    · dsimp only
      rw [hGs (τ, y) hy, smul_zero, norm_zero]
      positivity
  rw [norm_smul]
  exact (mul_le_mul hmt hnorm_y (norm_nonneg _) (le_max_right _ _)).trans_eq (by ring)

private theorem time_mollify_field_smoothness
    {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U)
    {k_t : ℝ → ℝ} (hkt : ContDiff ℝ ∞ k_t)
    {k_p : P → ℝ} (hkp : ContDiff ℝ ∞ k_p)
    (νR : C(Icc 0 T, ProbabilityMeasure P)) (ρR : Z → ℝ) (FR : Z → V)
    (hνR_supp : ∀ t : Icc 0 T, (νR t : Measure P) (Metric.closedBall (0 : P) R)ᶜ = 0)
    (hρR_i : Integrable ρR (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume))
    (hFR_i : Integrable FR (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume))
    (h_suppR : ∀ p : Z, p.2 ∉ Metric.closedBall (0 : P) R → ρR p = 0 ∧ FR p = 0)
    (ρ_ε : Z → ℝ) (F_ε : Z → V)
    (hρ_cont : Continuous ρ_ε)
    (hρ_conv_kern : ∀ t ∈ Ioo 0 T, ∀ z : P, ρ_ε (t, z) =
      ∫ y, k_p (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) ∂(probabilityCurveKernel hT νR t))
    (hF_conv : ∀ t ∈ Ioo 0 T, ∀ z : P, F_ε (t, z) =
      (∫ y in Metric.closedBall (0 : P) R,
        k_p (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • FR (t, y)) +
        ρ_ε (t, z) • gradient U z.1 -
        (∫ y in Metric.closedBall (0 : P) R,
          k_p (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • (ρR (t, y) • gradient U y.1))) :
    ContDiff ℝ ∞ (timeMollifyField k_t T F_ε) := by
  have hI_M : ContDiff ℝ ∞ (fun p : Z =>
      ∫ τ in Ioo 0 T, k_t (p.1 - τ) * ρ_ε (τ, p.2)) := by
    have h_dens := contDiff_galilean_time_mollify_density hT hR νR hνR_supp hkt hkp
    suffices h_eq : (fun p : Z => ∫ τ in Ioo 0 T, k_t (p.1 - τ) * ρ_ε (τ, p.2)) =
        (fun p : Z => ∫ τ in Ioo 0 T, k_t (p.1 - τ) *
          ∫ y, k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) ∂(probabilityCurveKernel hT νR τ)) by
      rw [h_eq]; exact h_dens
    funext p
    refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun τ hτ => ?_)
    rw [hρ_conv_kern τ hτ p.2]
  have hρR_grad_i : Integrable (fun q : Z => ρR q • gradient U q.2.1)
      (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume) := by
    have hgrad_cont : Continuous (gradient U) := (contDiff_gradient_of_smooth hU).continuous
    obtain ⟨M_U, hM_U⟩ := (isCompact_closedBall (0 : P) R).bddAbove_image
      (hgrad_cont.comp continuous_fst).norm.continuousOn
    refine (hρR_i.norm.const_mul (max M_U 0)).mono'
      ((hρR_i.aestronglyMeasurable).smul (hgrad_cont.comp continuous_snd.fst).aestronglyMeasurable)
      (Eventually.of_forall fun q => ?_)
    by_cases hq : q.2 ∈ Metric.closedBall (0 : P) R
    · rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul ((hM_U ⟨q.2, hq, rfl⟩).trans (le_max_left _ _)) le_rfl (abs_nonneg _) (le_max_right _ _)
    · rw [(h_suppR q hq).1, zero_smul, norm_zero]
      exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
  have hF₁ := contDiff_galilean_time_mollify_field hT hR hkt hkp hFR_i fun q hq => (h_suppR q hq).2
  have hF₂ : ContDiff ℝ ∞ (fun p : Z =>
      (∫ τ in Ioo 0 T, k_t (p.1 - τ) * ρ_ε (τ, p.2)) • gradient U p.2.1) :=
    hI_M.smul ((contDiff_gradient_of_smooth hU).comp contDiff_snd.fst)
  have hF₃ := contDiff_galilean_time_mollify_field hT hR hkt hkp hρR_grad_i fun q hq => by
    rw [(h_suppR q hq).1, zero_smul]
  suffices h_eq : timeMollifyField k_t T F_ε = fun p : Z =>
      (∫ τ in Ioo 0 T, k_t (p.1 - τ) • ∫ y in Metric.closedBall (0 : P) R,
        k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) • FR (τ, y)) +
      (∫ τ in Ioo 0 T, k_t (p.1 - τ) * ρ_ε (τ, p.2)) • gradient U p.2.1 -
      (∫ τ in Ioo 0 T, k_t (p.1 - τ) • ∫ y in Metric.closedBall (0 : P) R,
        k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) • (ρR (τ, y) • gradient U y.1)) by
    rw [h_eq]; exact (hF₁.add hF₂).sub hF₃
  funext p
  have h_t1 := time_mollify_field_integrableOn hT hR hkt hkp hFR_i (fun q hq => (h_suppR q hq).2) p
  have h_t3 : IntegrableOn (fun τ : ℝ => k_t (p.1 - τ) • ∫ y in Metric.closedBall (0 : P) R,
      k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) • (ρR (τ, y) • gradient U y.1)) (Ioo 0 T) :=
    time_mollify_field_integrableOn hT hR hkt hkp hρR_grad_i
      (fun q hq => by rw [(h_suppR q hq).1, zero_smul]) p
  have h_t2 : IntegrableOn (fun τ : ℝ => k_t (p.1 - τ) • (ρ_ε (τ, p.2) • gradient U p.2.1)) (Ioo 0 T) :=
    ((hkt.continuous.comp (continuous_const.sub continuous_id)).smul
      ((hρ_cont.comp (continuous_id.prodMk continuous_const)).smul continuous_const)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h_eq_F : (∫ τ in Ioo 0 T, k_t (p.1 - τ) • F_ε (τ, p.2)) =
      ∫ τ in Ioo 0 T,
        ((k_t (p.1 - τ) • ∫ y in Metric.closedBall (0 : P) R,
          k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) • FR (τ, y)) +
        k_t (p.1 - τ) • (ρ_ε (τ, p.2) • gradient U p.2.1)) -
        (k_t (p.1 - τ) • ∫ y in Metric.closedBall (0 : P) R,
          k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) • (ρR (τ, y) • gradient U y.1)) := by
    refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun τ hτ => ?_)
    rw [hF_conv τ hτ p.2, smul_sub, smul_add]
  have h12 : IntegrableOn (fun τ : ℝ =>
      (k_t (p.1 - τ) • ∫ y in Metric.closedBall (0 : P) R,
        k_p (p.2.1 - y.1 - τ • (p.2.2 - y.2), p.2.2 - y.2) • FR (τ, y)) +
      k_t (p.1 - τ) • (ρ_ε (τ, p.2) • gradient U p.2.1)) (Ioo 0 T) :=
    h_t1.add h_t2
  have h_t2_eq : (∫ τ in Ioo 0 T, k_t (p.1 - τ) • (ρ_ε (τ, p.2) • gradient U p.2.1)) =
      (∫ τ in Ioo 0 T, k_t (p.1 - τ) * ρ_ε (τ, p.2)) • gradient U p.2.1 := by
    rw [← integral_smul_const]
    refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun τ _ => ?_)
    rw [smul_smul]
  dsimp only [timeMollifyField]
  rw [h_eq_F, integral_sub h12 h_t3, integral_add h_t1 h_t2, h_t2_eq]

private theorem time_mollify_smoothness
    {T R δ₀ : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) (hδ₀ : 0 < δ₀)
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U)
    {k_t : ℝ → ℝ} (hkt : ContDiff ℝ ∞ k_t)
    {k_p : P → ℝ} (hkp : ContDiff ℝ ∞ k_p)
    {Φ : ℝ × P → P} (hΦ_sm : ContDiff ℝ ∞ Φ)
    (νR : C(Icc 0 T, ProbabilityMeasure P)) (ρR : Z → ℝ) (FR : Z → V)
    (hνR_supp : ∀ t : Icc 0 T, (νR t : Measure P) (Metric.closedBall (0 : P) R)ᶜ = 0)
    (hρR_i : Integrable ρR (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume))
    (hFR_i : Integrable FR (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume))
    (h_suppR : ∀ p : Z, p.2 ∉ Metric.closedBall (0 : P) R → ρR p = 0 ∧ FR p = 0)
    (ρ_ε : Z → ℝ) (F_ε : Z → V)
    (hρ_cont : Continuous ρ_ε)
    (hρ_sm : ∀ t : ℝ, ContDiff ℝ ∞ (fun z : P => ρ_ε (t, z)))
    (_hρ_conv : ∀ t ∈ Icc 0 T, ∀ z : P, ρ_ε (t, z) =
      ∫ y in Metric.closedBall (0 : P) R,
        k_p (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) * ρR (t, y))
    (hF_conv : ∀ t ∈ Ioo 0 T, ∀ z : P, F_ε (t, z) =
      (∫ y in Metric.closedBall (0 : P) R,
        k_p (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • FR (t, y)) +
        ρ_ε (t, z) • gradient U z.1 -
        (∫ y in Metric.closedBall (0 : P) R,
          k_p (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • (ρR (t, y) • gradient U y.1)))
    (hρ_conv_kern : ∀ t ∈ Ioo 0 T, ∀ z : P, ρ_ε (t, z) =
      ∫ y, k_p (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) ∂(probabilityCurveKernel hT νR t))
    (hρ_ext_cont : Continuous (extendedDensity T Φ ρ_ε)) :
    ContDiff ℝ ∞ (timeMollifyDensity k_t δ₀ T (extendedDensity T Φ ρ_ε)) ∧
      ContDiff ℝ ∞ (timeMollifyField k_t T F_ε) :=
  ⟨time_mollify_density_smoothness hT hR hδ₀ hkt hkp hΦ_sm νR hνR_supp ρ_ε hρ_sm hρ_conv_kern
      hρ_ext_cont,
    time_mollify_field_smoothness hT hR hU hkt hkp νR ρR FR hνR_supp hρR_i hFR_i h_suppR ρ_ε F_ε
      hρ_cont hρ_conv_kern hF_conv⟩

private theorem time_mollify_basic_and_pde
    {T R₁ δ₀ δ : ℝ} (_hT : 0 ≤ T) (_hR₁ : 0 ≤ R₁) (hδ₀ : 0 < δ₀) (hδ : δ ∈ Ioc 0 (δ₀ / 2))
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U)
    {Φ : ℝ × P → P}
    (_ν_ε : C(Icc 0 T, ProbabilityMeasure P)) (ρ_ε : Z → ℝ) (F_ε : Z → V)
    (hρ_cont : Continuous ρ_ε) (hρ_nn : ∀ p, 0 ≤ ρ_ε p)
    (hF_vac : ∀ p, ρ_ε p = 0 → F_ε p = 0)
    (hF_supp : ∀ p : Z, p.2 ∉ Metric.closedBall (0 : P) R₁ → F_ε p = 0)
    (hF_i : Integrable F_ε (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume))
    (hρ_ext_cont : Continuous (extendedDensity T Φ ρ_ε))
    (hρ_ext_nn : ∀ p, 0 ≤ extendedDensity T Φ ρ_ε p)
    (hρ_ext_supp : ∀ τ ∈ Icc (-δ₀) (T + δ₀), ∀ z ∉ Metric.closedBall (0 : P) (R₁ + 1),
      extendedDensity T Φ ρ_ε (τ, z) = 0)
    (hρ_ext_mass : ∀ τ ∈ Icc (-δ₀) (T + δ₀), (∫ z : P, extendedDensity T Φ ρ_ε (τ, z)) = 1)
    (_hJ_ext_i : Integrable (extendedCurrent U (extendedDensity T Φ ρ_ε) (extendedField T F_ε))
      (((volume : Measure ℝ).restrict (Ioo (-δ₀) (T + δ₀))).prod volume))
    (hPDE_ext : HasWeakDivergenceZero
      ⟨Ioo (-δ₀) (T + δ₀) ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
      volume (extendedCurrent U (extendedDensity T Φ ρ_ε) (extendedField T F_ε)))
    (ρ_δ_sm : ContDiff ℝ ∞ (timeMollifyDensity (scaledTimeKernel compactRecoveryTimeKernel δ) δ₀ T
      (extendedDensity T Φ ρ_ε))) :
    let ζ_δ := scaledTimeKernel compactRecoveryTimeKernel δ
    let ρ_δ := timeMollifyDensity ζ_δ δ₀ T (extendedDensity T Φ ρ_ε)
    let F_δ := timeMollifyField ζ_δ T F_ε
    (∀ p, 0 ≤ ρ_δ p) ∧
      (∀ p : Z, p.2 ∉ Metric.closedBall (0 : P) (R₁ + 1) → ρ_δ p = 0 ∧ F_δ p = 0) ∧
      (∀ p, ρ_δ p = 0 → F_δ p = 0) ∧
      (∀ t ∈ Icc 0 T, (∫ z : P, ρ_δ (t, z)) = 1) ∧
      (∃ ν_δ : C(Icc 0 T, ProbabilityMeasure P),
        (∀ t : Icc 0 T, (ν_δ t : Measure P) =
          volume.withDensity (fun z => ENNReal.ofReal (ρ_δ (t.1, z)))) ∧
        (∀ t : Icc 0 T, (ν_δ t : Measure P) (Metric.closedBall (0 : P) (R₁ + 1))ᶜ = 0)) ∧
      HasWeakDivergenceZero ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
        (fun p => (ρ_δ p, (ρ_δ p • p.2.2, -(ρ_δ p • gradient U p.2.1) + F_δ p))) := by
  intro ζ_δ ρ_δ F_δ
  have hζ := compactRecoveryTimeKernel_props
  have hζδ := scaledTimeKernel_props hζ.1 hζ.2.1 hζ.2.2.1 hζ.2.2.2.1 hζ.2.2.2.2.1
    hζ.2.2.2.2.2 hδ.1
  let ρ_ext := extendedDensity T Φ ρ_ε
  let F_ext := extendedField T F_ε
  let J_ext := extendedCurrent U ρ_ext F_ext
  have h_nn (p : Z) : 0 ≤ ρ_δ p :=
    setIntegral_nonneg measurableSet_Ioo fun τ _ => mul_nonneg (hζδ.2.2.1 _) (hρ_ext_nn _)
  have h_supp (p : Z) (hp : p.2 ∉ Metric.closedBall (0 : P) (R₁ + 1)) : ρ_δ p = 0 ∧ F_δ p = 0 := by
    have hpR₁ : p.2 ∉ Metric.closedBall (0 : P) R₁ := fun hm =>
      hp (Metric.closedBall_subset_closedBall (by linarith) hm)
    constructor
    · refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      simp [hρ_ext_supp τ (Ioo_subset_Icc_self hτ) p.2 hp]
    · refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ _
      simp [hF_supp (τ, p.2) hpR₁]
  have hζ_out (s : ℝ) (hs : δ < |s|) : ζ_δ s = 0 := by
    by_contra hnz
    exact hs.not_ge (hζδ.2.2.2.2.2 s hnz)
  have h_vac (p : Z) (hp0 : ρ_δ p = 0) : F_δ p = 0 := by
    have h_sub : Ioo 0 T ⊆ Ioo (-δ₀) (T + δ₀) := fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have h_cont_full : Continuous (fun τ : ℝ => ζ_δ (p.1 - τ) * ρ_ext (τ, p.2)) :=
      (hζδ.1.continuous.comp (continuous_const.sub continuous_id)).mul
        (hρ_ext_cont.comp (continuous_id.prodMk continuous_const))
    have h_int_full : IntegrableOn (fun τ : ℝ => ζ_δ (p.1 - τ) * ρ_ext (τ, p.2)) (Ioo (-δ₀) (T + δ₀)) :=
      h_cont_full.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h_le : (∫ τ in Ioo 0 T, ζ_δ (p.1 - τ) * ρ_ε (τ, p.2)) ≤
        ∫ τ in Ioo (-δ₀) (T + δ₀), ζ_δ (p.1 - τ) * ρ_ext (τ, p.2) := by
      have h_eq_mid : (∫ τ in Ioo 0 T, ζ_δ (p.1 - τ) * ρ_ε (τ, p.2)) =
          ∫ τ in Ioo 0 T, ζ_δ (p.1 - τ) * ρ_ext (τ, p.2) := by
        refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun τ hτ => ?_)
        simp [ρ_ext, extendedDensity, not_lt.mpr hτ.1.le, hτ.2.le]
      rw [h_eq_mid]
      exact setIntegral_mono_set h_int_full
        (Eventually.of_forall fun τ => mul_nonneg (hζδ.2.2.1 _) (hρ_ext_nn _))
        (Eventually.of_forall fun _ h => h_sub h)
    have h_ge : 0 ≤ ∫ τ in Ioo 0 T, ζ_δ (p.1 - τ) * ρ_ε (τ, p.2) :=
      setIntegral_nonneg measurableSet_Ioo fun τ _ => mul_nonneg (hζδ.2.2.1 _) (hρ_nn _)
    have h_eq0 : (∫ τ in Ioo 0 T, ζ_δ (p.1 - τ) * ρ_ε (τ, p.2)) = 0 := by
      have hp0' : (∫ τ in Ioo (-δ₀) (T + δ₀), ζ_δ (p.1 - τ) * ρ_ext (τ, p.2)) = 0 := hp0
      linarith
    have h_cont_ε : Continuous (fun τ : ℝ => ζ_δ (p.1 - τ) * ρ_ε (τ, p.2)) :=
      (hζδ.1.continuous.comp (continuous_const.sub continuous_id)).mul
        (hρ_cont.comp (continuous_id.prodMk continuous_const))
    have h_int_ε : IntegrableOn (fun τ : ℝ => ζ_δ (p.1 - τ) * ρ_ε (τ, p.2)) (Ioo 0 T) :=
      h_cont_ε.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h_ae0 : (fun τ : ℝ => ζ_δ (p.1 - τ) * ρ_ε (τ, p.2)) =ᵐ[volume.restrict (Ioo 0 T)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun τ => mul_nonneg (hζδ.2.2.1 _) (hρ_nn _)) h_int_ε).mp h_eq0
    have h_pt0 : ∀ τ ∈ Ioo 0 T, ζ_δ (p.1 - τ) * ρ_ε (τ, p.2) = 0 := by
      intro τ hτ
      by_contra hnz
      let U_op : Set ℝ := {y : ℝ | ζ_δ (p.1 - y) * ρ_ε (y, p.2) ≠ 0} ∩ Ioo 0 T
      have hU_open : IsOpen U_op :=
        (isOpen_ne.preimage h_cont_ε).inter isOpen_Ioo
      have hU_pos : 0 < volume U_op := hU_open.measure_pos volume ⟨τ, hnz, hτ⟩
      have hU_zero : volume U_op = 0 := by
        have h_sub_ae : U_op ⊆ {y : ℝ | ζ_δ (p.1 - y) * ρ_ε (y, p.2) ≠ 0} := inter_subset_left
        have h_ae' : volume.restrict (Ioo 0 T) U_op = 0 := measure_mono_null h_sub_ae (ae_iff.mp h_ae0)
        rwa [Measure.restrict_apply hU_open.measurableSet,
          inter_eq_self_of_subset_left inter_subset_right] at h_ae'
      exact hU_pos.ne' hU_zero
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rcases mul_eq_zero.mp (h_pt0 τ hτ) with h1 | h2
    · simp [h1]
    · simp [hF_vac (τ, p.2) h2]
  have h_mass (t : ℝ) (ht : t ∈ Icc 0 T) : (∫ z : P, ρ_δ (t, z)) = 1 := by
    have h_kernel_mass : (∫ τ in Ioo (-δ₀) (T + δ₀), ζ_δ (t - τ)) = 1 := by
      have h_eq_all : (∫ τ in Ioo (-δ₀) (T + δ₀), ζ_δ (t - τ)) = ∫ τ : ℝ, ζ_δ (t - τ) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ => hζ_out (t - τ) ?_
        have hnot : τ ≤ -δ₀ ∨ T + δ₀ ≤ τ := by
          by_contra h
          push Not at h
          exact hτ h
        have h_abs : δ₀ ≤ |t - τ| := by
          rcases hnot with h1 | h2
          · exact le_trans (by linarith [ht.1, h1]) (le_abs_self _)
          · exact le_trans (by linarith [ht.2, h2]) (neg_le_abs _)
        exact lt_of_lt_of_le (by linarith [hδ.2, hδ₀]) h_abs
      rw [h_eq_all, integral_sub_left_eq_self ζ_δ volume t, hζδ.2.2.2.1]
    have h_fub : Integrable (fun q : ℝ × P => ζ_δ (t - q.1) * ρ_ext (q.1, q.2))
        (((volume : Measure ℝ).restrict (Ioo (-δ₀) (T + δ₀))).prod volume) := by
      let K : Set Z := Icc (-δ₀) (T + δ₀) ×ˢ Metric.closedBall (0 : P) (R₁ + 1)
      have hK_c : IsCompact K := isCompact_Icc.prod (isCompact_closedBall (0 : P) (R₁ + 1))
      have h_cont : Continuous (fun q : Z => ζ_δ (t - q.1) * ρ_ext (q.1, q.2)) :=
        (hζδ.1.continuous.comp (continuous_const.sub continuous_fst)).mul hρ_ext_cont
      obtain ⟨M, hM⟩ := hK_c.bddAbove_image h_cont.norm.continuousOn
      refine ((integrableOn_const (C := max M 0)
        (measure_prod_Icc_closedBall_lt_top (-δ₀) (T + δ₀) (-δ₀) (T + δ₀) (R₁ + 1)).ne).integrable_indicator
        (measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet)).mono'
        h_cont.aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
        with q hq
      by_cases hz : q.2 ∈ Metric.closedBall (0 : P) (R₁ + 1)
      · have hqK : q ∈ K := ⟨Ioo_subset_Icc_self hq, hz⟩
        change _ ≤ K.indicator (fun _ => max M 0) q
        rw [Set.indicator_of_mem hqK]
        exact (hM ⟨q, hqK, rfl⟩).trans (le_max_left _ _)
      · dsimp only [ρ_ext]
        rw [hρ_ext_supp q.1 (Ioo_subset_Icc_self hq) q.2 hz, mul_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) q
    change (∫ z : P, ∫ τ in Ioo (-δ₀) (T + δ₀), ζ_δ (t - τ) * ρ_ext (τ, z)) = 1
    rw [← integral_integral_swap h_fub]
    have h_in_eq : (∫ τ in Ioo (-δ₀) (T + δ₀), ∫ z : P, ζ_δ (t - τ) * ρ_ext (τ, z)) =
        ∫ τ in Ioo (-δ₀) (T + δ₀), ζ_δ (t - τ) := by
      refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun τ hτ => ?_)
      rw [integral_const_mul, hρ_ext_mass τ (Ioo_subset_Icc_self hτ), mul_one]
    rw [h_in_eq, h_kernel_mass]
  have h_prob : ∃ ν_δ : C(Icc 0 T, ProbabilityMeasure P),
      (∀ t : Icc 0 T, (ν_δ t : Measure P) =
        volume.withDensity (fun z => ENNReal.ofReal (ρ_δ (t.1, z)))) ∧
      (∀ t : Icc 0 T, (ν_δ t : Measure P) (Metric.closedBall (0 : P) (R₁ + 1))ᶜ = 0) := by
    let ν_raw : Icc 0 T → ProbabilityMeasure P := fun t =>
      ⟨volume.withDensity (fun z => ENNReal.ofReal (ρ_δ (t.1, z))),
        isProbabilityMeasure_withDensity_ofReal
          (Eventually.of_forall fun z => h_nn (t.1, z))
          (h_mass t.1 t.2)⟩
    have h_cont_ν : Continuous ν_raw := galilean_toProb_continuous ν_raw (fun _ => rfl)
      ρ_δ_sm.continuous (fun t => ρ_δ_sm.comp (contDiff_const.prodMk contDiff_id))
      h_nn fun t _ z hz => (h_supp (t, z) hz).1
    refine ⟨⟨ν_raw, h_cont_ν⟩, fun _ => rfl, fun t => ?_⟩
    change (volume.withDensity (fun z => ENNReal.ofReal (ρ_δ (t.1, z))))
      (Metric.closedBall (0 : P) (R₁ + 1))ᶜ = 0
    rw [withDensity_apply _ Metric.isClosed_closedBall.isOpen_compl.measurableSet]
    refine setLIntegral_eq_zero Metric.isClosed_closedBall.isOpen_compl.measurableSet
      (fun z hz => ?_)
    simp [(h_supp (t.1, z) hz).1]
  have h_pde : HasWeakDivergenceZero ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
      volume (fun p => (ρ_δ p, (ρ_δ p • p.2.2, -(ρ_δ p • gradient U p.2.1) + F_δ p))) := by
    let Ω₀ : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    let ν_s : Measure ℝ := (volume : Measure ℝ).restrict (Metric.closedBall (0 : ℝ) δ)
    have h_trans (s : ℝ) (hs : s ∈ Metric.closedBall (0 : ℝ) δ) :
        HasWeakDivergenceZero Ω₀ volume (fun p => J_ext (p.1 - s, p.2)) := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
      have h_sub_dom : ∀ p ∈ (Ω₀ : Set Z), p - (s, (0 : P)) ∈
          (⟨Ioo (-δ₀) (T + δ₀) ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ : Opens Z) := by
        intro p hp
        have ⟨hs1, hs2⟩ := abs_le.mp hs
        refine ⟨⟨by simp only [Prod.fst_sub]; linarith [hp.1.1, hs1, hs2, hδ.2],
          by simp only [Prod.fst_sub]; linarith [hp.1.2, hs1, hs2, hδ.2]⟩, trivial⟩
      convert hasWeakDivergenceZero_translate hPDE_ext (s, (0 : P)) h_sub_dom using 1
      funext ⟨t, z⟩
      congr 1
      ext <;> simp
    have h_prod_i : ∀ K : Set Z, K ⊆ Ω₀ → IsCompact K →
        Integrable (fun q : Z × ℝ => ζ_δ q.2 • J_ext (q.1.1 - q.2, q.1.2))
          ((volume.restrict K).prod ν_s) := by
      intro K hKΩ hKc
      have hgrad_cont : Continuous (gradient U) := (contDiff_gradient_of_smooth hU).continuous
      let J₀_ext : Z → Z := fun p => (ρ_ext p, (ρ_ext p • p.2.2, -(ρ_ext p • gradient U p.2.1)))
      have hJ0_cont : Continuous (fun q : Z × ℝ => ζ_δ q.2 • J₀_ext (q.1.1 - q.2, q.1.2)) :=
        (hζδ.1.continuous.comp continuous_snd).smul
          ((hρ_ext_cont.comp ((continuous_fst.fst.sub continuous_snd).prodMk continuous_fst.snd)).prodMk
            (((hρ_ext_cont.comp ((continuous_fst.fst.sub continuous_snd).prodMk continuous_fst.snd)).smul
              continuous_fst.snd.snd).prodMk
              (((hρ_ext_cont.comp ((continuous_fst.fst.sub continuous_snd).prodMk continuous_fst.snd)).smul
                (hgrad_cont.comp continuous_fst.snd.fst)).neg)))
      have hK_prod : IsCompact (K ×ˢ Metric.closedBall (0 : ℝ) δ) :=
        hKc.prod (isCompact_closedBall (0 : ℝ) δ)
      have hνs_fin : IsFiniteMeasure ν_s :=
        ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact (isCompact_closedBall (0 : ℝ) δ).measure_lt_top⟩
      have hμK_fin : IsFiniteMeasure (volume.restrict K) :=
        ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hKc.measure_lt_top⟩
      have hJ0_i : Integrable (fun q : Z × ℝ => ζ_δ q.2 • J₀_ext (q.1.1 - q.2, q.1.2))
          ((volume.restrict K).prod ν_s) := by
        obtain ⟨M, hM⟩ := hK_prod.bddAbove_image hJ0_cont.norm.continuousOn
        refine (integrable_const (max M 0)).mono' hJ0_cont.aestronglyMeasurable ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hKc.measurableSet),
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Metric.isClosed_closedBall.measurableSet)]
          with q hq1 hq2
        exact (hM ⟨q, ⟨hq1, hq2⟩, rfl⟩).trans (le_max_left _ _)
      have hF_pad_i : Integrable (fun q : Z × ℝ => ζ_δ q.2 • ((0 : ℝ), ((0 : V), F_ext (q.1.1 - q.2, q.1.2))))
          ((volume.restrict K).prod ν_s) := by
        let G : Z × ℝ → V := fun q => ζ_δ q.2 • F_ext (q.1.1 - q.2, q.1.2)
        have hF_i_vol : Integrable F_ext volume := by
          have h_ind : F_ext = (Ioo 0 T ×ˢ (univ : Set P)).indicator F_ε := by
            ext p; simp [F_ext, extendedField, Set.indicator_apply]
          rw [h_ind]
          have hF_on : IntegrableOn F_ε (Ioo 0 T ×ˢ (univ : Set P)) volume := by
            rw [IntegrableOn, ← prod_volume_restrict_Ioo 0 T]
            exact hF_i
          exact IntegrableOn.integrable_indicator hF_on (measurableSet_Ioo.prod MeasurableSet.univ)
        have hF_vol_aem : AEStronglyMeasurable F_ext volume := hF_i_vol.aestronglyMeasurable
        let e_shear (r : ℝ) : Z ≃ᵐ Z := Homeomorph.toMeasurableEquiv
          { toFun := fun p => (p.1 - r, p.2)
            invFun := fun p => (p.1 + r, p.2)
            left_inv := fun p => by ext <;> simp
            right_inv := fun p => by ext <;> simp
            continuous_toFun := (continuous_fst.sub continuous_const).prodMk continuous_snd
            continuous_invFun := (continuous_fst.add continuous_const).prodMk continuous_snd }
        have h_shear_mp (r : ℝ) : MeasurePreserving (fun p : Z => (p.1 - r, p.2)) volume volume := by
          rw [Measure.volume_eq_prod (α := ℝ) (β := P)]
          exact (measurePreserving_sub_right (volume : Measure ℝ) r).prod (MeasurePreserving.id _)
        have hG_aem : AEStronglyMeasurable G ((volume.restrict K).prod ν_s) := by
          let shearFn : Z × ℝ → Z := fun q => (q.1.1 - q.2, q.1.2)
          have h_shear : Continuous shearFn :=
            (continuous_fst.fst.sub continuous_snd).prodMk continuous_fst.snd
          have h_qmp : QuasiMeasurePreserving shearFn ((volume.restrict K).prod ν_s) volume := by
            refine ⟨h_shear.measurable.aemeasurable, ?_⟩
            intro s h0
            obtain ⟨t, hst, ht, ht0⟩ := exists_measurable_superset_of_null h0
            have h_map_t : Measure.map shearFn ((volume.restrict K).prod ν_s) t = 0 := by
              rw [Measure.map_apply h_shear.measurable ht]
              have h_le1 : ((volume.restrict K).prod ν_s) (shearFn ⁻¹' t) =
                  ∫⁻ q : Z × ℝ, t.indicator 1 (shearFn q) ∂((volume.restrict K).prod ν_s) := by
                have h_ind_pre : (shearFn ⁻¹' t).indicator (1 : Z × ℝ → ℝ≥0∞) =
                    fun q => t.indicator 1 (shearFn q) := by
                  ext q; by_cases hq : shearFn q ∈ t <;> simp [hq]
                rw [← h_ind_pre, lintegral_indicator_one (ht.preimage h_shear.measurable)]
              have h_le2 : (∫⁻ q : Z × ℝ, t.indicator 1 (shearFn q) ∂((volume.restrict K).prod ν_s)) ≤
                  (ν_s univ) * ∫⁻ z : Z, t.indicator 1 z := by
                rw [lintegral_prod_symm (fun q : Z × ℝ => t.indicator 1 (shearFn q))
                  ((measurable_one.indicator ht).comp h_shear.measurable).aemeasurable]
                calc
                  ∫⁻ r : ℝ, ∫⁻ p : Z, t.indicator 1 (p.1 - r, p.2) ∂(volume.restrict K) ∂ν_s
                      ≤ ∫⁻ r : ℝ, ∫⁻ p : Z, t.indicator 1 (p.1 - r, p.2) ∂volume ∂ν_s :=
                    lintegral_mono fun _ => setLIntegral_le_lintegral _ _
                  _ = ∫⁻ r : ℝ, ∫⁻ p : Z, t.indicator 1 p ∂volume ∂ν_s :=
                    lintegral_congr fun r =>
                      (h_shear_mp r).lintegral_comp_emb (e_shear r).measurableEmbedding (t.indicator 1)
                  _ = (ν_s univ) * ∫⁻ p : Z, t.indicator 1 p := by
                    rw [lintegral_const, mul_comm]
              have h_t0 : (∫⁻ p : Z, t.indicator 1 p) = 0 := by
                rw [lintegral_indicator_one ht, ht0]
              exact le_antisymm (h_le1 ▸ h_le2.trans (by rw [h_t0, mul_zero])) bot_le
            exact measure_mono_null hst h_map_t
          exact (hζδ.1.continuous.comp continuous_snd).aestronglyMeasurable.smul
            (hF_vol_aem.comp_quasiMeasurePreserving h_qmp)
        obtain ⟨M_ζ, hM_ζ⟩ := (isCompact_closedBall (0 : ℝ) δ).bddAbove_image
          hζδ.1.continuous.norm.continuousOn
        have hG_i : Integrable G ((volume.restrict K).prod ν_s) := by
          refine ⟨hG_aem, ?_⟩
          change (∫⁻ q : Z × ℝ, ‖ζ_δ q.2 • F_ext (q.1.1 - q.2, q.1.2)‖ₑ
            ∂((volume.restrict K).prod ν_s)) < ⊤
          rw [lintegral_prod_symm _ hG_aem.eNorm]
          have h_in_le (r : ℝ) : (∫⁻ p : Z, ‖ζ_δ r • F_ext (p.1 - r, p.2)‖ₑ ∂(volume.restrict K)) ≤
              ‖max M_ζ 0‖ₑ * ∫⁻ p : Z, ‖F_ext p‖ₑ := by
            by_cases hr : r ∈ Metric.closedBall (0 : ℝ) δ
            · calc
                ∫⁻ p : Z, ‖ζ_δ r • F_ext (p.1 - r, p.2)‖ₑ ∂(volume.restrict K)
                    ≤ ∫⁻ p : Z, ‖max M_ζ 0‖ₑ * ‖F_ext (p.1 - r, p.2)‖ₑ ∂(volume.restrict K) := by
                  refine lintegral_mono fun p => ?_
                  rw [eNorm_smul]
                  have h_bd : ‖ζ_δ r‖ₑ ≤ ‖max M_ζ 0‖ₑ := by
                    rw [← ofReal_norm, ← ofReal_norm]
                    exact ENNReal.ofReal_le_ofReal
                      (((hM_ζ ⟨r, hr, rfl⟩).trans (le_max_left _ _)).trans (le_abs_self _))
                  gcongr
                _ ≤ ∫⁻ p : Z, ‖max M_ζ 0‖ₑ * ‖F_ext (p.1 - r, p.2)‖ₑ ∂volume :=
                  setLIntegral_le_lintegral _ _
                _ = ‖max M_ζ 0‖ₑ * ∫⁻ p : Z, ‖F_ext p‖ₑ := by
                  have h_aem_r : AEStronglyMeasurable (fun p : Z => F_ext (p.1 - r, p.2)) volume :=
                    hF_vol_aem.comp_quasiMeasurePreserving (h_shear_mp r).quasiMeasurePreserving
                  calc
                    ∫⁻ p : Z, ‖max M_ζ 0‖ₑ * ‖F_ext (p.1 - r, p.2)‖ₑ ∂volume =
                        ‖max M_ζ 0‖ₑ * ∫⁻ p : Z, ‖F_ext (p.1 - r, p.2)‖ₑ ∂volume :=
                      lintegral_const_mul'' _ h_aem_r.eNorm
                    _ = ‖max M_ζ 0‖ₑ * ∫⁻ p : Z, ‖F_ext p‖ₑ := by
                      congr 1
                      exact (h_shear_mp r).lintegral_comp_emb (e_shear r).measurableEmbedding
                        (fun z => ‖F_ext z‖ₑ)
            · rw [hζ_out r (by simpa [Metric.mem_closedBall, Real.dist_eq] using hr)]
              simp
          refine lt_of_le_of_lt (lintegral_mono fun r => h_in_le r) ?_
          rw [lintegral_const]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hF_i_vol.2) (measure_lt_top ν_s _)
        have h_pad : Integrable (fun q : Z × ℝ => ((0 : ℝ), ((0 : V), G q)))
            ((volume.restrict K).prod ν_s) :=
          (integrable_zero _ _ _).prodMk ((integrable_zero _ _ _).prodMk hG_i)
        have h_eq_pad : (fun q : Z × ℝ => ((0 : ℝ), ((0 : V), G q))) =
            fun q => ζ_δ q.2 • ((0 : ℝ), ((0 : V), F_ext (q.1.1 - q.2, q.1.2))) := by
          ext q <;> simp [G, Prod.smul_mk]
        exact h_eq_pad ▸ h_pad
      have h_eq_add : (fun q : Z × ℝ => ζ_δ q.2 • J₀_ext (q.1.1 - q.2, q.1.2) +
          ζ_δ q.2 • ((0 : ℝ), ((0 : V), F_ext (q.1.1 - q.2, q.1.2)))) =
          fun q : Z × ℝ => ζ_δ q.2 • J_ext (q.1.1 - q.2, q.1.2) := by
        funext q
        rw [← smul_add]
        congr 1
        simp [J₀_ext, J_ext, extendedCurrent, Prod.mk_add_mk]
      exact h_eq_add ▸ (hJ0_i.fun_add hF_pad_i)
    have h_avg := hasWeakDivergenceZero_parameter_average
      (ae_restrict_of_forall_mem Metric.isClosed_closedBall.measurableSet h_trans) h_prod_i
    have h_ae_slice : ∀ᵐ p : Z ∂(volume.restrict Ω₀),
        Integrable (fun τ : ℝ => F_ε (τ, p.2)) (volume.restrict (Ioo 0 T)) := by
      have h_swap : Integrable (fun q : P × ℝ => F_ε (q.2, q.1))
          ((volume : Measure P).prod ((volume : Measure ℝ).restrict (Ioo 0 T))) := hF_i.swap
      have h_p : ∀ᵐ z : P ∂volume, Integrable (fun τ : ℝ => F_ε (τ, z)) (volume.restrict (Ioo 0 T)) :=
        ((integrable_prod_iff h_swap.aestronglyMeasurable).mp h_swap).1
      rw [show (volume.restrict (Ω₀ : Set Z)) = ((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume
        from (prod_volume_restrict_Ioo 0 T).symm]
      exact Measure.quasiMeasurePreserving_snd.ae h_p
    refine h_avg.congr_ae ?_
    filter_upwards [ae_restrict_mem Ω₀.isOpen.measurableSet, h_ae_slice] with p hp h_slice
    have h_slice_ext : Integrable (fun τ : ℝ => F_ext (τ, p.2)) volume := by
      have h_ind : (fun τ : ℝ => F_ext (τ, p.2)) = (Ioo 0 T).indicator (fun τ => F_ε (τ, p.2)) := by
        ext τ; simp [F_ext, extendedField, Set.indicator_apply]
      rw [h_ind]
      exact IntegrableOn.integrable_indicator h_slice measurableSet_Ioo
    have h_sub_mp : MeasurePreserving (fun s : ℝ => p.1 - s) volume volume :=
      volume.measurePreserving_sub_left p.1
    have h_ρ_s : Integrable (fun s : ℝ => ζ_δ s * ρ_ext (p.1 - s, p.2)) volume :=
      ((hζδ.1.continuous.comp continuous_id).mul
        (hρ_ext_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).integrable_of_hasCompactSupport
        hζδ.2.1.mul_right
    have h_F_s : Integrable (fun s : ℝ => ζ_δ s • F_ext (p.1 - s, p.2)) volume := by
      obtain ⟨M_ζ, hM_ζ⟩ := (isCompact_closedBall (0 : ℝ) δ).bddAbove_image hζδ.1.continuous.norm.continuousOn
      have h_F_shift : Integrable (fun s : ℝ => F_ext (p.1 - s, p.2)) volume :=
        (h_sub_mp.integrable_comp_emb (Homeomorph.subLeft p.1).measurableEmbedding).mpr h_slice_ext
      refine (h_F_shift.norm.const_mul (max M_ζ 0)).mono'
        ((hζδ.1.continuous.aestronglyMeasurable).smul h_F_shift.aestronglyMeasurable)
        (Eventually.of_forall fun s => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      by_cases hs : s ∈ Metric.closedBall (0 : ℝ) δ
      · exact mul_le_mul ((hM_ζ ⟨s, hs, rfl⟩).trans (le_max_left _ _)) le_rfl (norm_nonneg _)
          (le_max_right _ _)
      · rw [hζ_out s (by simpa [Metric.mem_closedBall, Real.dist_eq] using hs), abs_zero, zero_mul]
        exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
    have h_eq_ρ_p : (∫ s in Metric.closedBall (0 : ℝ) δ, ζ_δ s * ρ_ext (p.1 - s, p.2)) = ρ_δ p := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
          rw [hζ_out s (by simpa [Metric.mem_closedBall, Real.dist_eq] using hs), zero_mul]]
      calc
        (∫ s : ℝ, ζ_δ s * ρ_ext (p.1 - s, p.2)) =
            ∫ τ : ℝ, ζ_δ (p.1 - τ) * ρ_ext (τ, p.2) := by
          simpa only [sub_sub_cancel] using
            integral_sub_left_eq_self (fun τ => ζ_δ (p.1 - τ) * ρ_ext (τ, p.2)) volume p.1
        _ = ρ_δ p := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ => ?_).symm
          have hnot : δ < |p.1 - τ| := by
            have hτ_out : τ ≤ -δ₀ ∨ T + δ₀ ≤ τ := by
              by_contra h; push Not at h; exact hτ h
            have h_abs : δ₀ ≤ |p.1 - τ| := by
              rcases hτ_out with h1 | h2
              · exact le_trans (by linarith [hp.1.1, h1]) (le_abs_self _)
              · exact le_trans (by linarith [hp.1.2, h2]) (neg_le_abs _)
            exact lt_of_lt_of_le (by linarith [hδ.2, hδ₀]) h_abs
          rw [hζ_out (p.1 - τ) hnot, zero_mul]
    have h_eq_F_p : (∫ s in Metric.closedBall (0 : ℝ) δ, ζ_δ s • F_ext (p.1 - s, p.2)) = F_δ p := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
          rw [hζ_out s (by simpa [Metric.mem_closedBall, Real.dist_eq] using hs), zero_smul]]
      calc
        (∫ s : ℝ, ζ_δ s • F_ext (p.1 - s, p.2)) =
            ∫ τ : ℝ, ζ_δ (p.1 - τ) • F_ext (τ, p.2) := by
          simpa only [sub_sub_cancel] using
            integral_sub_left_eq_self (fun τ => ζ_δ (p.1 - τ) • F_ext (τ, p.2)) volume p.1
        _ = F_δ p := by
          calc
            ∫ τ : ℝ, ζ_δ (p.1 - τ) • F_ext (τ, p.2) =
                ∫ τ in Ioo 0 T, ζ_δ (p.1 - τ) • F_ext (τ, p.2) := by
              refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ => ?_).symm
              dsimp only [F_ext, extendedField]
              simp [hτ]
            _ = F_δ p := by
              refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun τ hτ => ?_)
              simp [F_ext, extendedField, hτ]
    have h_int_J : IntegrableOn (fun s => ζ_δ s • J_ext (p.1 - s, p.2))
        (Metric.closedBall (0 : ℝ) δ) := by
      have h_eq_J : (fun s => (ζ_δ s * ρ_ext (p.1 - s, p.2),
          ((ζ_δ s * ρ_ext (p.1 - s, p.2)) • p.2.2,
            -((ζ_δ s * ρ_ext (p.1 - s, p.2)) • gradient U p.2.1) + ζ_δ s • F_ext (p.1 - s, p.2)))) =
          fun s => ζ_δ s • J_ext (p.1 - s, p.2) := by
        funext s
        ext <;> simp [J_ext, extendedCurrent, Prod.smul_mk, smul_eq_mul, smul_add, smul_neg, smul_smul]
      rw [← h_eq_J]
      exact (h_ρ_s.integrableOn.prodMk
        ((h_ρ_s.smul_const p.2.2).integrableOn.prodMk
          ((h_ρ_s.smul_const (gradient U p.2.1)).neg.integrableOn.fun_add h_F_s.integrableOn)))
    have h_fst_eq : (∫ s in Metric.closedBall (0 : ℝ) δ, ζ_δ s • J_ext (p.1 - s, p.2)).1 = ρ_δ p := by
      change ContinuousLinearMap.fst ℝ ℝ (V × V)
        (∫ s in Metric.closedBall (0 : ℝ) δ, ζ_δ s • J_ext (p.1 - s, p.2)) = ρ_δ p
      rw [← (ContinuousLinearMap.fst ℝ ℝ (V × V)).integral_comp_comm h_int_J]
      simpa [J_ext, extendedCurrent, smul_eq_mul] using h_eq_ρ_p
    have h_snd1_eq : (∫ s in Metric.closedBall (0 : ℝ) δ, ζ_δ s • J_ext (p.1 - s, p.2)).2.1 =
        ρ_δ p • p.2.2 := by
      let π₁ : Z →L[ℝ] V := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ ℝ (V × V))
      change π₁ (∫ s in Metric.closedBall (0 : ℝ) δ, ζ_δ s • J_ext (p.1 - s, p.2)) = ρ_δ p • p.2.2
      rw [← π₁.integral_comp_comm h_int_J]
      calc
        ∫ s in Metric.closedBall (0 : ℝ) δ, π₁ (ζ_δ s • J_ext (p.1 - s, p.2)) =
            ∫ s in Metric.closedBall (0 : ℝ) δ, (ζ_δ s * ρ_ext (p.1 - s, p.2)) • p.2.2 := by
          refine setIntegral_congr_ae Metric.isClosed_closedBall.measurableSet
            (Eventually.of_forall fun s _ => ?_)
          simp [π₁, J_ext, extendedCurrent, Prod.smul_mk, smul_smul]
        _ = (∫ s in Metric.closedBall (0 : ℝ) δ, ζ_δ s * ρ_ext (p.1 - s, p.2)) • p.2.2 :=
          integral_smul_const _ _
        _ = ρ_δ p • p.2.2 := by rw [h_eq_ρ_p]
    have h_snd2_eq : (∫ s in Metric.closedBall (0 : ℝ) δ, ζ_δ s • J_ext (p.1 - s, p.2)).2.2 =
        -(ρ_δ p • gradient U p.2.1) + F_δ p := by
      let π₂ : Z →L[ℝ] V := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ ℝ (V × V))
      change π₂ (∫ s in Metric.closedBall (0 : ℝ) δ, ζ_δ s • J_ext (p.1 - s, p.2)) =
        -(ρ_δ p • gradient U p.2.1) + F_δ p
      rw [← π₂.integral_comp_comm h_int_J]
      have h_split_s : (∫ s in Metric.closedBall (0 : ℝ) δ,
          π₂ (ζ_δ s • J_ext (p.1 - s, p.2))) =
          (∫ s in Metric.closedBall (0 : ℝ) δ, -((ζ_δ s * ρ_ext (p.1 - s, p.2)) • gradient U p.2.1)) +
            ∫ s in Metric.closedBall (0 : ℝ) δ, ζ_δ s • F_ext (p.1 - s, p.2) := by
        have h_neg_s : IntegrableOn
            (fun s => -((ζ_δ s * ρ_ext (p.1 - s, p.2)) • gradient U p.2.1))
            (Metric.closedBall (0 : ℝ) δ) :=
          (h_ρ_s.smul_const (gradient U p.2.1)).neg.integrableOn
        rw [← integral_add h_neg_s h_F_s.integrableOn]
        refine setIntegral_congr_ae Metric.isClosed_closedBall.measurableSet
          (Eventually.of_forall fun s _ => ?_)
        simp [π₂, J_ext, extendedCurrent, Prod.smul_mk, smul_add, smul_neg, smul_smul]
      rw [h_split_s, integral_neg, integral_smul_const, h_eq_ρ_p, h_eq_F_p]
    exact Prod.ext h_fst_eq (Prod.ext h_snd1_eq h_snd2_eq)
  refine ⟨h_nn, h_supp, h_vac, h_mass, h_prob, h_pde⟩

private theorem time_mollify_uniform_pointwise
    {T R₁ δ₀ : ℝ} (_hT : 0 ≤ T) (_hR₁ : 0 ≤ R₁) (hδ₀ : 0 < δ₀)
    {Φ : ℝ × P → P} (ρ_ε : Z → ℝ)
    (hρ_supp : ∀ t ∈ Icc 0 T, ∀ z ∉ Metric.closedBall (0 : P) R₁, ρ_ε (t, z) = 0)
    (hρ_ext_cont : Continuous (extendedDensity T Φ ρ_ε))
    (hρ_ext_supp : ∀ τ ∈ Icc (-δ₀) (T + δ₀), ∀ z ∉ Metric.closedBall (0 : P) (R₁ + 1),
      extendedDensity T Φ ρ_ε (τ, z) = 0)
    (hρ_ext_eq : ∀ t ∈ Icc 0 T, ∀ z : P, extendedDensity T Φ ρ_ε (t, z) = ρ_ε (t, z)) :
    ∀ η > 0, ∃ δ₁ ∈ Ioo 0 (δ₀ / 2), ∀ δ ∈ Ioc 0 δ₁, ∀ t ∈ Icc 0 T, ∀ z : P,
      |timeMollifyDensity (scaledTimeKernel compactRecoveryTimeKernel δ) δ₀ T
        (extendedDensity T Φ ρ_ε) (t, z) - ρ_ε (t, z)| ≤ η := by
  intro η hη
  let ρ_ext := extendedDensity T Φ ρ_ε
  let K : Set Z := Icc (-δ₀) (T + δ₀) ×ˢ Metric.closedBall (0 : P) (R₁ + 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall (0 : P) (R₁ + 1))
  have huc := hK.uniformContinuousOn_of_continuous hρ_ext_cont.continuousOn
  obtain ⟨δ', hδ', huc_δ'⟩ := (Metric.uniformContinuousOn_iff.mp huc) η hη
  let δ₁ : ℝ := min (δ₀ / 4) (δ' / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
  have hδ₁_lt : δ₁ < δ₀ / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt⟩, fun δ hδ t ht z => ?_⟩
  let ζ_δ := scaledTimeKernel compactRecoveryTimeKernel δ
  have hζ := compactRecoveryTimeKernel_props
  have hζδ := scaledTimeKernel_props hζ.1 hζ.2.1 hζ.2.2.1 hζ.2.2.2.1 hζ.2.2.2.2.1
    hζ.2.2.2.2.2 hδ.1
  have hζ_out (s : ℝ) (hs : δ < |s|) : ζ_δ s = 0 := by
    by_contra hnz
    exact hs.not_ge (hζδ.2.2.2.2.2 s hnz)
  by_cases hz : z ∈ Metric.closedBall (0 : P) (R₁ + 1)
  · have ht_ext : ρ_ext (t, z) = ρ_ε (t, z) := hρ_ext_eq t ht z
    have hK_tz : (t, z) ∈ K := ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hz⟩
    have h_kmass : (∫ τ in Ioo (-δ₀) (T + δ₀), ζ_δ (t - τ)) = 1 := by
      have h_all : (∫ τ in Ioo (-δ₀) (T + δ₀), ζ_δ (t - τ)) = ∫ τ : ℝ, ζ_δ (t - τ) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ => hζ_out (t - τ) ?_
        have hnot : τ ≤ -δ₀ ∨ T + δ₀ ≤ τ := by
          by_contra h; push Not at h; exact hτ h
        have h_abs : δ₀ ≤ |t - τ| := by
          rcases hnot with h1 | h2
          · exact le_trans (by linarith [ht.1, h1]) (le_abs_self _)
          · exact le_trans (by linarith [ht.2, h2]) (neg_le_abs _)
        have hδ_half : δ ≤ δ₀ / 2 := hδ.2.trans hδ₁_lt.le
        exact lt_of_lt_of_le (by linarith [hδ_half, hδ₀]) h_abs
      rw [h_all, integral_sub_left_eq_self ζ_δ volume t, hζδ.2.2.2.1]
    have h_i1 : IntegrableOn (fun τ : ℝ => ζ_δ (t - τ) * ρ_ext (τ, z)) (Ioo (-δ₀) (T + δ₀)) :=
      ((hζδ.1.continuous.comp (continuous_const.sub continuous_id)).mul
        (hρ_ext_cont.comp (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have h_i2 : IntegrableOn (fun τ : ℝ => ζ_δ (t - τ) * ρ_ext (t, z)) (Ioo (-δ₀) (T + δ₀)) :=
      ((hζδ.1.continuous.comp (continuous_const.sub continuous_id)).mul_const _).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have h_diff_eq : timeMollifyDensity ζ_δ δ₀ T ρ_ext (t, z) - ρ_ε (t, z) =
        ∫ τ in Ioo (-δ₀) (T + δ₀), ζ_δ (t - τ) * (ρ_ext (τ, z) - ρ_ext (t, z)) := by
      rw [← ht_ext]
      have h_mul_pt : ρ_ext (t, z) = ∫ τ in Ioo (-δ₀) (T + δ₀), ζ_δ (t - τ) * ρ_ext (t, z) := by
        rw [integral_mul_const, h_kmass, one_mul]
      conv_lhs => rhs; rw [h_mul_pt]
      dsimp only [timeMollifyDensity]
      rw [← integral_sub h_i1 h_i2]
      refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun τ _ => ?_)
      ring
    rw [h_diff_eq]
    calc
      ‖∫ τ in Ioo (-δ₀) (T + δ₀), ζ_δ (t - τ) * (ρ_ext (τ, z) - ρ_ext (t, z))‖
          ≤ ∫ τ in Ioo (-δ₀) (T + δ₀), ‖ζ_δ (t - τ) * (ρ_ext (τ, z) - ρ_ext (t, z))‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ τ in Ioo (-δ₀) (T + δ₀), ζ_δ (t - τ) * η := by
        have h_lhs_i : IntegrableOn (fun τ : ℝ => ‖ζ_δ (t - τ) * (ρ_ext (τ, z) - ρ_ext (t, z))‖)
            (Ioo (-δ₀) (T + δ₀)) := by
          refine ((h_i1.sub h_i2).congr (Eventually.of_forall fun τ => ?_)).norm
          change ζ_δ (t - τ) * ρ_ext (τ, z) - ζ_δ (t - τ) * ρ_ext (t, z) = _
          ring
        have h_rhs_i : IntegrableOn (fun τ : ℝ => ζ_δ (t - τ) * η) (Ioo (-δ₀) (T + δ₀)) :=
          ((hζδ.1.continuous.comp (continuous_const.sub continuous_id)).mul_const η).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        refine setIntegral_mono_on h_lhs_i h_rhs_i measurableSet_Ioo fun τ hτ => ?_
        change ‖ζ_δ (t - τ) * (ρ_ext (τ, z) - ρ_ext (t, z))‖ ≤ ζ_δ (t - τ) * η
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hζδ.2.2.1 _)]
        by_cases h_dist : δ < |t - τ|
        · have h0 : scaledTimeKernel compactRecoveryTimeKernel δ (t - τ) = 0 :=
            hζ_out (t - τ) h_dist
          dsimp only [ζ_δ]
          rw [h0, zero_mul, zero_mul]
        · push Not at h_dist
          have hK_τz : (τ, z) ∈ K := ⟨Ioo_subset_Icc_self hτ, hz⟩
          have h_d : dist (τ, z) (t, z) < δ' := by
            rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _), abs_sub_comm]
            exact lt_of_le_of_lt (h_dist.trans (hδ.2.trans (min_le_right _ _))) (by linarith)
          exact mul_le_mul_of_nonneg_left (huc_δ' (τ, z) hK_τz (t, z) hK_tz h_d).le (hζδ.2.2.1 _)
      _ = η := by rw [integral_mul_const, h_kmass, one_mul]
  · have hzR₁ : z ∉ Metric.closedBall (0 : P) R₁ := fun hm =>
      hz (Metric.closedBall_subset_closedBall (by linarith) hm)
    have h0_δ : timeMollifyDensity ζ_δ δ₀ T ρ_ext (t, z) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      simp [ρ_ext, hρ_ext_supp τ (Ioo_subset_Icc_self hτ) z hz]
    rw [h0_δ, hρ_supp t ht z hzR₁, sub_zero, abs_zero]
    exact hη.le

private theorem klDiv_compact_uniform_close
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    [IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (w x)))]
    {Φ : E → ℝ} (hΦ_cont : Continuous Φ) (c₀ : ℝ)
    (hlogw : ∀ x, -Real.log (w x) = Φ x + c₀)
    {R M : ℝ} (_hR : 0 ≤ R) (_hM : 0 ≤ M)
    {r₁ r₂ : E → ℝ}
    (hr₁_m : Measurable r₁) (hr₁_nn : ∀ x, 0 ≤ r₁ x)
    (hr₁_i : Integrable r₁ volume) (hr₁_mass : (∫ x, r₁ x) = 1)
    (hr₁_supp : ∀ x ∉ Metric.closedBall (0 : E) R, r₁ x = 0)
    (hr₁_le : ∀ x, r₁ x ≤ M + 1)
    (hr₂_m : Measurable r₂) (hr₂_nn : ∀ x, 0 ≤ r₂ x)
    (hr₂_i : Integrable r₂ volume) (hr₂_mass : (∫ x, r₂ x) = 1)
    (hr₂_supp : ∀ x ∉ Metric.closedBall (0 : E) R, r₂ x = 0)
    (hr₂_le : ∀ x, r₂ x ≤ M + 1)
    (hfin₂ : klDiv (volume.withDensity (fun x => ENNReal.ofReal (r₂ x)))
      (volume.withDensity (fun x => ENNReal.ofReal (w x))) ≠ ⊤)
    {η_pt η_log M_Φ : ℝ} (_hη_pt : 0 ≤ η_pt)
    (h_pt : ∀ x, |r₁ x - r₂ x| ≤ η_pt)
    (h_log : ∀ a ∈ Icc (0 : ℝ) (M + 1), ∀ b ∈ Icc (0 : ℝ) (M + 1),
      |a - b| ≤ η_pt → |a * Real.log a - b * Real.log b| ≤ η_log)
    (hM_Φ : ∀ x ∈ Metric.closedBall (0 : E) R, |Φ x| ≤ M_Φ) :
    klDiv (volume.withDensity (fun x => ENNReal.ofReal (r₁ x)))
        (volume.withDensity (fun x => ENNReal.ofReal (w x))) ≠ ⊤ ∧
      |(klDiv (volume.withDensity (fun x => ENNReal.ofReal (r₁ x)))
          (volume.withDensity (fun x => ENNReal.ofReal (w x)))).toReal -
        (klDiv (volume.withDensity (fun x => ENNReal.ofReal (r₂ x)))
          (volume.withDensity (fun x => ENNReal.ofReal (w x)))).toReal| ≤
        (volume.real (Metric.closedBall (0 : E) R)) * (η_log + M_Φ * η_pt) := by
  let μ_E : Measure E := volume.withDensity (fun x => ENNReal.ofReal (w x))
  have hK : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall (0 : E) R
  have h_log₁_i : Integrable (fun x => r₁ x * Real.log (r₁ x)) volume := by
    obtain ⟨M_l, hM_l⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M + 1)).bddAbove_image
      Real.continuous_mul_log.norm.continuousOn
    refine ((integrableOn_const (C := max M_l 0)
      (measure_closedBall_lt_top (x := (0 : E)) (r := R)).ne).integrable_indicator
      Metric.isClosed_closedBall.measurableSet).mono'
      (Real.continuous_mul_log.measurable.comp hr₁_m).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.closedBall (0 : E) R
    · rw [Set.indicator_of_mem hx]
      exact (hM_l ⟨r₁ x, ⟨hr₁_nn x, hr₁_le x⟩, rfl⟩).trans (le_max_left _ _)
    · rw [hr₁_supp x hx, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) x
  have hfin₁ : klDiv (volume.withDensity (fun x => ENNReal.ofReal (r₁ x))) μ_E ≠ ⊤ :=
    klDiv_compact_ne_top_of_integrable hw_cont hw_pos hΦ_cont c₀ hlogw
      hr₁_m hr₁_nn hr₁_i hr₁_mass hr₁_supp h_log₁_i
  have hkl₁ := klDiv_compact_withDensity_eq hw_cont hw_pos hΦ_cont c₀ hlogw
    hr₁_m hr₁_nn hr₁_i hr₁_mass hr₁_supp hfin₁
  have hkl₂ := klDiv_compact_withDensity_eq hw_cont hw_pos hΦ_cont c₀ hlogw
    hr₂_m hr₂_nn hr₂_i hr₂_mass hr₂_supp hfin₂
  have h_pot_i (r : E → ℝ) (hm : Measurable r) (hi : Integrable r volume)
      (hsupp : ∀ x ∉ Metric.closedBall (0 : E) R, r x = 0) :
      Integrable (fun x => r x * Φ x) volume := by
    obtain ⟨M_P, hM_P⟩ := hK.bddAbove_image hΦ_cont.norm.continuousOn
    refine (hi.norm.const_mul (max M_P 0)).mono' (hm.aestronglyMeasurable.mul hΦ_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.closedBall (0 : E) R
    · rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM_P ⟨x, hx, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)
    · rw [hsupp x hx, zero_mul, norm_zero]
      positivity
  have hp₁ := h_pot_i r₁ hr₁_m hr₁_i hr₁_supp
  have hp₂ := h_pot_i r₂ hr₂_m hr₂_i hr₂_supp
  have h_log_sub_i : Integrable (fun x => r₁ x * Real.log (r₁ x) - r₂ x * Real.log (r₂ x)) volume :=
    h_log₁_i.sub hkl₂.1
  have h_pot_sub_i : Integrable (fun x => (r₁ x - r₂ x) * Φ x) volume := by
    refine (hp₁.sub hp₂).congr (Eventually.of_forall fun x => ?_)
    change r₁ x * Φ x - r₂ x * Φ x = _
    ring
  have h_sub : (klDiv (volume.withDensity (fun x => ENNReal.ofReal (r₁ x))) μ_E).toReal -
      (klDiv (volume.withDensity (fun x => ENNReal.ofReal (r₂ x))) μ_E).toReal =
      ∫ x in Metric.closedBall (0 : E) R,
        (r₁ x * Real.log (r₁ x) - r₂ x * Real.log (r₂ x)) + (r₁ x - r₂ x) * Φ x := by
    rw [hkl₁.2, hkl₂.2]
    have h_eq1 : (∫ x, r₁ x * Real.log (r₁ x)) - ∫ x, r₂ x * Real.log (r₂ x) =
        ∫ x in Metric.closedBall (0 : E) R, r₁ x * Real.log (r₁ x) - r₂ x * Real.log (r₂ x) := by
      rw [← integral_sub h_log₁_i hkl₂.1]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      rw [hr₁_supp x hx, hr₂_supp x hx, zero_mul, sub_self]
    have h_eq2 : (∫ x, r₁ x * Φ x) - ∫ x, r₂ x * Φ x =
        ∫ x in Metric.closedBall (0 : E) R, (r₁ x - r₂ x) * Φ x := by
      rw [← integral_sub hp₁ hp₂]
      have h_eq_fn : (fun x => r₁ x * Φ x - r₂ x * Φ x) = fun x => (r₁ x - r₂ x) * Φ x := by
        ext x; ring
      rw [h_eq_fn]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      rw [hr₁_supp x hx, hr₂_supp x hx, sub_self, zero_mul]
    calc
      ((∫ x, r₁ x * Real.log (r₁ x)) + (∫ x, r₁ x * Φ x) + c₀) -
          ((∫ x, r₂ x * Real.log (r₂ x)) + (∫ x, r₂ x * Φ x) + c₀) =
          ((∫ x, r₁ x * Real.log (r₁ x)) - ∫ x, r₂ x * Real.log (r₂ x)) +
            ((∫ x, r₁ x * Φ x) - ∫ x, r₂ x * Φ x) := by ring
      _ = (∫ x in Metric.closedBall (0 : E) R, r₁ x * Real.log (r₁ x) - r₂ x * Real.log (r₂ x)) +
            ∫ x in Metric.closedBall (0 : E) R, (r₁ x - r₂ x) * Φ x := by rw [h_eq1, h_eq2]
      _ = _ := by rw [← integral_add h_log_sub_i.integrableOn h_pot_sub_i.integrableOn]
  refine ⟨hfin₁, ?_⟩
  rw [h_sub]
  calc
    ‖∫ x in Metric.closedBall (0 : E) R,
        (r₁ x * Real.log (r₁ x) - r₂ x * Real.log (r₂ x)) + (r₁ x - r₂ x) * Φ x‖
        ≤ ∫ x in Metric.closedBall (0 : E) R,
          ‖(r₁ x * Real.log (r₁ x) - r₂ x * Real.log (r₂ x)) + (r₁ x - r₂ x) * Φ x‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Metric.closedBall (0 : E) R, (η_log + M_Φ * η_pt) := by
      refine setIntegral_mono_on (h_log_sub_i.add h_pot_sub_i).norm.integrableOn
        (integrableOn_const (measure_closedBall_lt_top (x := (0 : E)) (r := R)).ne)
        Metric.isClosed_closedBall.measurableSet fun x hx => ?_
      have h_b1 : |r₁ x * Real.log (r₁ x) - r₂ x * Real.log (r₂ x)| ≤ η_log :=
        h_log (r₁ x) ⟨hr₁_nn x, hr₁_le x⟩ (r₂ x) ⟨hr₂_nn x, hr₂_le x⟩ (h_pt x)
      have h_b2 : |(r₁ x - r₂ x) * Φ x| ≤ M_Φ * η_pt := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul (hM_Φ x hx) (h_pt x) (abs_nonneg _) ((abs_nonneg _).trans (hM_Φ x hx))
      exact (norm_add_le _ _).trans (add_le_add h_b1 h_b2)
    _ = volume.real (Metric.closedBall (0 : E) R) * (η_log + M_Φ * η_pt) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def]

private theorem time_mollify_uniform_density_limits
    {T R₁ δ₀ : ℝ} (hT : 0 ≤ T) (hR₁ : 0 ≤ R₁) (hδ₀ : 0 < δ₀)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {Φ : ℝ × P → P} (ν_ε : C(Icc 0 T, ProbabilityMeasure P)) (ρ_ε : Z → ℝ)
    (hρ_cont : Continuous ρ_ε) (hρ_nn : ∀ p, 0 ≤ ρ_ε p)
    (hρ_supp : ∀ t ∈ Icc 0 T, ∀ z ∉ Metric.closedBall (0 : P) R₁, ρ_ε (t, z) = 0)
    (hν_vol : ∀ t : Icc 0 T, (ν_ε t : Measure P) =
      volume.withDensity (fun z => ENNReal.ofReal (ρ_ε (t.1, z))))
    (hent_ε : ∀ t : Icc 0 T,
      klDiv (ν_ε t : Measure P) ((gibbsMeasure volume U hZ).prod (stdGaussian V)) ≠ ⊤ ∧
      klDiv ((ν_ε t : Measure P).fst) (gibbsMeasure volume U hZ) ≠ ⊤)
    (hρ_ext_cont : Continuous (extendedDensity T Φ ρ_ε))
    (hρ_ext_supp : ∀ τ ∈ Icc (-δ₀) (T + δ₀), ∀ z ∉ Metric.closedBall (0 : P) (R₁ + 1),
      extendedDensity T Φ ρ_ε (τ, z) = 0)
    (hρ_ext_eq : ∀ t ∈ Icc 0 T, ∀ z : P, extendedDensity T Φ ρ_ε (t, z) = ρ_ε (t, z))
    (ν_δ : ∀ δ ∈ Ioc 0 (δ₀ / 2), C(Icc 0 T, ProbabilityMeasure P))
    (h_δ_props : ∀ (δ : ℝ) (hδ : δ ∈ Ioc 0 (δ₀ / 2)),
      let ρ_δ := timeMollifyDensity (scaledTimeKernel compactRecoveryTimeKernel δ) δ₀ T
        (extendedDensity T Φ ρ_ε)
      (∀ p, 0 ≤ ρ_δ p) ∧
      (∀ p : Z, p.2 ∉ Metric.closedBall (0 : P) (R₁ + 1) → ρ_δ p = 0) ∧
      (∀ t ∈ Icc 0 T, (∫ z : P, ρ_δ (t, z)) = 1) ∧
      Continuous ρ_δ ∧
      (∀ t : Icc 0 T, (ν_δ δ hδ t : Measure P) =
        volume.withDensity (fun z => ENNReal.ofReal (ρ_δ (t.1, z)))) ∧
      (∀ t : Icc 0 T, (ν_δ δ hδ t : Measure P) (Metric.closedBall (0 : P) (R₁ + 1))ᶜ = 0)) :
    let ζ := compactRecoveryTimeKernel
    let ρ_δ := fun δ => timeMollifyDensity (scaledTimeKernel ζ δ) δ₀ T (extendedDensity T Φ ρ_ε)
    Tendsto (fun δ : ℝ => ∫ p in Ioo 0 T ×ˢ (univ : Set P),
      (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ δ p - ρ_ε p|) (𝓝[>] 0) (𝓝 0) ∧
    (∀ η > 0, ∃ δ₁, ∃ (hδ₁ : δ₁ ∈ Ioo 0 (δ₀ / 2)), ∀ (δ : ℝ) (hδ : δ ∈ Ioc 0 δ₁),
      let hδ_full : δ ∈ Ioc 0 (δ₀ / 2) := ⟨hδ.1, hδ.2.trans hδ₁.2.le⟩
      ∀ t : Icc 0 T,
        wasserstein 2 ((ν_δ δ hδ_full t).map (WithLp.toLp 2)) ((ν_ε t).map (WithLp.toLp 2)) ≤ ENNReal.ofReal η ∧
        klDiv (ν_δ δ hδ_full t : Measure P) ((gibbsMeasure volume U hZ).prod (stdGaussian V)) ≠ ⊤ ∧
        |(klDiv (ν_δ δ hδ_full t : Measure P) ((gibbsMeasure volume U hZ).prod (stdGaussian V))).toReal -
          (klDiv (ν_ε t : Measure P) ((gibbsMeasure volume U hZ).prod (stdGaussian V))).toReal| ≤ η ∧
        klDiv ((ν_δ δ hδ_full t : Measure P).fst) (gibbsMeasure volume U hZ) ≠ ⊤ ∧
        |(klDiv ((ν_δ δ hδ_full t : Measure P).fst) (gibbsMeasure volume U hZ)).toReal -
          (klDiv ((ν_ε t : Measure P).fst) (gibbsMeasure volume U hZ)).toReal| ≤ η) := by
  intro ζ ρ_δ
  have h_pt_unif := time_mollify_uniform_pointwise hT hR₁ hδ₀ ρ_ε hρ_supp hρ_ext_cont
    hρ_ext_supp hρ_ext_eq
  have h_wL1 : Tendsto (fun δ : ℝ => ∫ p in Ioo 0 T ×ˢ (univ : Set P),
      (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ δ p - ρ_ε p|) (𝓝[>] 0) (𝓝 0) := by
    let C_w : ℝ := 1 + (R₁ + 1) ^ 2 + (R₁ + 1) ^ 2
    let V_ball : ℝ := volume.real (Metric.closedBall (0 : P) (R₁ + 1))
    let C_tot : ℝ := (T + 1) * (V_ball + 1) * (C_w + 1)
    have hC_pos : 0 < C_tot := by positivity
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    obtain ⟨δ₁, hδ₁, h_unif⟩ := h_pt_unif (η / (2 * C_tot)) (by positivity)
    refine ⟨δ₁, hδ₁.1, fun δ hδ_gt hδ_dist => ?_⟩
    rw [Real.dist_eq, sub_zero] at hδ_dist ⊢
    have hδ_mem : δ ∈ Ioc 0 δ₁ := ⟨hδ_gt, (le_abs_self δ).trans hδ_dist.le⟩
    have hδ_full : δ ∈ Ioc 0 (δ₀ / 2) := ⟨hδ_mem.1, hδ_mem.2.trans hδ₁.2.le⟩
    have hp_supp := (h_δ_props δ hδ_full).2.1
    have hp_cont := (h_δ_props δ hδ_full).2.2.2.1
    let S : Set Z := Icc 0 T ×ˢ Metric.closedBall (0 : P) (R₁ + 1)
    have hS_c : IsCompact S := isCompact_Icc.prod (isCompact_closedBall (0 : P) (R₁ + 1))
    have hS_lt : volume S < ⊤ := hS_c.measure_lt_top
    have h_f_cont : Continuous (fun p : Z => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ δ p - ρ_ε p|) :=
      ((continuous_const.add (continuous_snd.fst.norm.pow 2)).add (continuous_snd.snd.norm.pow 2)).mul
        ((hp_cont.sub hρ_cont).abs)
    have h_f_i : IntegrableOn (fun p : Z => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ δ p - ρ_ε p|)
        (Ioo 0 T ×ˢ (univ : Set P)) := by
      refine (integrableOn_const hS_lt.ne (C := C_w * (η / (2 * C_tot)))).integrable_indicator
        hS_c.measurableSet |>.integrableOn.mono' ?_ ?_
      · refine h_f_cont.aestronglyMeasurable.restrict
      · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with p hp
        have ht : p.1 ∈ Icc 0 T := Ioo_subset_Icc_self hp.1
        by_cases hz : p.2 ∈ Metric.closedBall (0 : P) (R₁ + 1)
        · have hpS : p ∈ S := ⟨ht, hz⟩
          rw [Set.indicator_of_mem hpS, Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
          have hn1 : ‖p.2.1‖ ≤ R₁ + 1 := (norm_fst_le p.2).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
          have hn2 : ‖p.2.2‖ ≤ R₁ + 1 := (norm_snd_le p.2).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
          have hw_le : 1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 ≤ C_w := by
            dsimp only [C_w]; nlinarith [norm_nonneg p.2.1, norm_nonneg p.2.2]
          exact mul_le_mul hw_le (h_unif δ hδ_mem p.1 ht p.2) (abs_nonneg _) (by positivity)
        · have hzR₁ : p.2 ∉ Metric.closedBall (0 : P) R₁ := fun hm =>
            hz (Metric.closedBall_subset_closedBall (by linarith) hm)
          dsimp only [ρ_δ]
          rw [hp_supp p hz, hρ_supp p.1 ht p.2 hzR₁, sub_self, abs_zero, mul_zero, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => by positivity) p
    have h_abs_nn : 0 ≤ ∫ p in Ioo 0 T ×ˢ (univ : Set P),
        (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ δ p - ρ_ε p| :=
      setIntegral_nonneg (measurableSet_Ioo.prod MeasurableSet.univ) fun _ _ =>
        mul_nonneg (by positivity) (abs_nonneg _)
    rw [abs_of_nonneg h_abs_nn]
    calc
      ∫ p in Ioo 0 T ×ˢ (univ : Set P), (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ δ p - ρ_ε p|
          ≤ ∫ p in Ioo 0 T ×ˢ (univ : Set P), S.indicator (fun _ => C_w * (η / (2 * C_tot))) p := by
        refine setIntegral_mono_on h_f_i
          ((integrableOn_const hS_lt.ne).integrable_indicator hS_c.measurableSet |>.integrableOn)
          (measurableSet_Ioo.prod MeasurableSet.univ) fun p hp => ?_
        have ht : p.1 ∈ Icc 0 T := Ioo_subset_Icc_self hp.1
        by_cases hz : p.2 ∈ Metric.closedBall (0 : P) (R₁ + 1)
        · have hpS : p ∈ S := ⟨ht, hz⟩
          rw [Set.indicator_of_mem hpS]
          have hn1 : ‖p.2.1‖ ≤ R₁ + 1 := (norm_fst_le p.2).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
          have hn2 : ‖p.2.2‖ ≤ R₁ + 1 := (norm_snd_le p.2).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
          have hw_le : 1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 ≤ C_w := by
            dsimp only [C_w]; nlinarith [norm_nonneg p.2.1, norm_nonneg p.2.2]
          exact mul_le_mul hw_le (h_unif δ hδ_mem p.1 ht p.2) (abs_nonneg _) (by positivity)
        · have hzR₁ : p.2 ∉ Metric.closedBall (0 : P) R₁ := fun hm =>
            hz (Metric.closedBall_subset_closedBall (by linarith) hm)
          dsimp only [ρ_δ]
          rw [hp_supp p hz, hρ_supp p.1 ht p.2 hzR₁, sub_self, abs_zero, mul_zero]
          exact Set.indicator_nonneg (fun _ _ => by positivity) p
      _ ≤ ∫ p : Z, S.indicator (fun _ => C_w * (η / (2 * C_tot))) p :=
        setIntegral_le_integral
          ((integrableOn_const hS_lt.ne).integrable_indicator hS_c.measurableSet)
          (Eventually.of_forall fun p => Set.indicator_nonneg (fun _ _ => by positivity) p)
      _ = volume.real S * (C_w * (η / (2 * C_tot))) := by
        rw [integral_indicator hS_c.measurableSet, setIntegral_const, smul_eq_mul, Measure.real_def]
      _ ≤ C_tot * (η / (2 * C_tot)) := by
        have hS_real : volume.real S = T * V_ball := by
          rw [Measure.real_def, Measure.volume_eq_prod (α := ℝ) (β := P),
            Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal hT]
          rfl
        rw [hS_real]
        have hVb : 0 ≤ V_ball := ENNReal.toReal_nonneg
        have hCw : 0 ≤ C_w := by dsimp only [C_w]; positivity
        have h_prod_le : T * V_ball * C_w ≤ C_tot := by
          dsimp only [C_tot]
          have h1 : T ≤ T + 1 := by linarith
          have h2 : V_ball ≤ V_ball + 1 := by linarith
          have h3 : C_w ≤ C_w + 1 := by linarith
          calc
            T * V_ball * C_w ≤ (T + 1) * V_ball * C_w := by gcongr
            _ ≤ (T + 1) * (V_ball + 1) * C_w := by gcongr
            _ ≤ (T + 1) * (V_ball + 1) * (C_w + 1) := by gcongr
        have hη_pos : 0 ≤ η / (2 * C_tot) := by positivity
        nlinarith
      _ = η / 2 := by field_simp
      _ < η := by linarith
  refine ⟨h_wL1, fun η hη => ?_⟩
  let Φ_P : P → ℝ := fun z => U z.1 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2
  have hΦP_cont : Continuous Φ_P :=
    (hU.continuous.comp continuous_fst).add
      (continuous_const.mul ((continuous_norm.pow 2).comp continuous_snd))
  let w : P → ℝ := fun z =>
    (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * MetaMathlibExt.stdGaussianPDFReal z.2
  let w_X : V → ℝ := fun x => Real.exp (-U x) / ∫ y, Real.exp (-U y)
  have hw_pos : ∀ z : P, 0 < w z := gibbs_phase_density_pos U hZ
  have hw_cont : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hwX_pos : ∀ x : V, 0 < w_X x := gibbs_density_pos hZ
  have hwX_cont : Continuous w_X := (Real.continuous_exp.comp hU.continuous.neg).div_const _
  have hμ_eq : (gibbsMeasure volume U hZ).prod (stdGaussian V) =
      volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hμX_eq : gibbsMeasure volume U hZ =
      volume.withDensity (fun x => ENNReal.ofReal (w_X x)) := rfl
  have : IsProbabilityMeasure (volume.withDensity (fun z => ENNReal.ofReal (w z))) := by
    rw [← hμ_eq]; infer_instance
  have : IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (w_X x))) := by
    rw [← hμX_eq]; infer_instance
  have hZ_pos : 0 < ∫ x : V, Real.exp (-U x) := integral_exp_pos hZ
  let c₀ : ℝ :=
    Real.log (∫ x : V, Real.exp (-U x)) -
      Real.log (((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹)
  let cX₀ : ℝ := Real.log (∫ y : V, Real.exp (-U y))
  have h_log_w (z : P) : -Real.log (w z) = Φ_P z + c₀ := by
    have h1 : 0 < Real.exp (-U z.1) / (∫ x : V, Real.exp (-U x)) := gibbs_density_pos hZ z.1
    have h2 : 0 < MetaMathlibExt.stdGaussianPDFReal z.2 := by
      unfold MetaMathlibExt.stdGaussianPDFReal; positivity
    have h3 : 0 < ((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹ := by positivity
    dsimp only [w]
    rw [Real.log_mul h1.ne' h2.ne', Real.log_div (Real.exp_pos _).ne' hZ_pos.ne']
    dsimp only [MetaMathlibExt.stdGaussianPDFReal]
    rw [Real.log_mul h3.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    dsimp only [Φ_P, c₀]; ring
  have h_log_wX (x : V) : -Real.log (w_X x) = U x + cX₀ := by
    dsimp only [w_X, cX₀]
    rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]; ring
  let KP : Set P := Metric.closedBall (0 : P) (R₁ + 1)
  let KV : Set V := Metric.closedBall (0 : V) (R₁ + 1)
  have hKP : IsCompact KP := isCompact_closedBall (0 : P) (R₁ + 1)
  have hKV : IsCompact KV := isCompact_closedBall (0 : V) (R₁ + 1)
  let eLp : P ≃ᵐ WithLp 2 P :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.toHomeomorph.toMeasurableEquiv
  have hM_lp_ex : ∃ M_lp ≥ (0 : ℝ), ∀ z ∈ KP, ‖WithLp.toLp 2 z‖ ^ 2 ≤ M_lp := by
    have hcont_lp : Continuous (WithLp.toLp 2 : P → WithLp 2 P) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous
    obtain ⟨M0, hM0⟩ := hKP.bddAbove_image ((continuous_norm.pow 2).comp hcont_lp).continuousOn
    exact ⟨max M0 0, le_max_right _ _, fun z hz => (hM0 ⟨z, hz, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨M_lp_val, hM_lp_nn, hM_lp_bd⟩ := hM_lp_ex
  obtain ⟨M_ε0, hM_ε0⟩ := (isCompact_Icc.prod hKP).bddAbove_image hρ_cont.norm.continuousOn
  let M_P : ℝ := max M_ε0 0
  have hM_P_nn : 0 ≤ M_P := le_max_right _ _
  have hρ_ε_le (t : Icc 0 T) (z : P) : ρ_ε (t.1, z) ≤ M_P := by
    by_cases hz : z ∈ KP
    · exact (le_abs_self _).trans ((hM_ε0 ⟨(t.1, z), ⟨t.2, hz⟩, rfl⟩).trans (le_max_left _ _))
    · have hzR₁ : z ∉ Metric.closedBall (0 : P) R₁ := fun hm =>
        hz (Metric.closedBall_subset_closedBall (by linarith) hm)
      rw [hρ_supp t.1 t.2 z hzR₁]; exact hM_P_nn
  let V_KV : ℝ := volume.real KV
  let V_KP : ℝ := volume.real KP
  let M_V : ℝ := V_KV * M_P
  have hM_V_nn : 0 ≤ M_V := mul_nonneg ENNReal.toReal_nonneg hM_P_nn
  obtain ⟨M_ΦP0, hM_ΦP0⟩ := hKP.bddAbove_image hΦP_cont.norm.continuousOn
  obtain ⟨M_U0, hM_U0⟩ := hKV.bddAbove_image hU.continuous.norm.continuousOn
  let M_ΦP : ℝ := max M_ΦP0 0
  let M_U : ℝ := max M_U0 0
  have huc_P := (isCompact_Icc (a := (0 : ℝ)) (b := M_P + 1)).uniformContinuousOn_of_continuous
    Real.continuous_mul_log.continuousOn
  have huc_V := (isCompact_Icc (a := (0 : ℝ)) (b := M_V + 1)).uniformContinuousOn_of_continuous
    Real.continuous_mul_log.continuousOn
  let η_P_log : ℝ := η / (2 * (V_KP + 1))
  let η_V_log : ℝ := η / (2 * (V_KV + 1))
  obtain ⟨dP_log, hdP_pos, hdP_uc⟩ := (Metric.uniformContinuousOn_iff.mp huc_P) η_P_log (by positivity)
  obtain ⟨dV_log, hdV_pos, hdV_uc⟩ := (Metric.uniformContinuousOn_iff.mp huc_V) η_V_log (by positivity)
  let η_w2 : ℝ := η ^ 2 / (2 * (M_lp_val + 1) * (V_KP + 1))
  let η_P_lin : ℝ := η / (2 * (M_ΦP + 1) * (V_KP + 1))
  let η_V_lin : ℝ := η / (2 * (M_U + 1) * (V_KV + 1) * (V_KV + 1))
  let η_pt : ℝ := min 1 (min η_w2 (min (dP_log / 2) (min η_P_lin
    (min (1 / (V_KV + 1)) (min (dV_log / (2 * (V_KV + 1))) η_V_lin)))))
  have hη_pt_pos : 0 < η_pt := by positivity
  obtain ⟨δ₁, hδ₁, h_unif⟩ := h_pt_unif η_pt hη_pt_pos
  refine ⟨δ₁, hδ₁, fun δ hδ t => ?_⟩
  have hδ_full : δ ∈ Ioc 0 (δ₀ / 2) := ⟨hδ.1, hδ.2.trans hδ₁.2.le⟩
  have hν_δ_spec := (h_δ_props δ hδ_full).2.2.2.2
  have hρδ_nn := (h_δ_props δ hδ_full).1
  have hρδ_supp := (h_δ_props δ hδ_full).2.1
  have hρδ_mass := (h_δ_props δ hδ_full).2.2.1
  have hρδ_cont := (h_δ_props δ hδ_full).2.2.2.1
  have hρδ_m : Measurable (fun z : P => ρ_δ δ (t.1, z)) :=
    (hρδ_cont.comp (continuous_const.prodMk continuous_id)).measurable
  have hρε_m : Measurable (fun z : P => ρ_ε (t.1, z)) :=
    (hρ_cont.comp (continuous_const.prodMk continuous_id)).measurable
  have hρδ_int : Integrable (fun z : P => ρ_δ δ (t.1, z)) volume :=
    integrable_of_lintegral_ofReal_lt_top hρδ_m.aestronglyMeasurable
      (Eventually.of_forall fun z => hρδ_nn (t.1, z)) (by
        rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hν_δ_spec.1 t]
        exact measure_lt_top _ _)
  have hρε_int : Integrable (fun z : P => ρ_ε (t.1, z)) volume :=
    integrable_of_lintegral_ofReal_lt_top hρε_m.aestronglyMeasurable
      (Eventually.of_forall fun z => hρ_nn (t.1, z)) (by
        rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hν_vol t]
        exact measure_lt_top _ _)
  have hρε_mass : (∫ z : P, ρ_ε (t.1, z)) = 1 := by
    have h1 := congrArg (fun m : Measure P => (m univ).toReal) (hν_vol t)
    rw [measure_univ, ENNReal.toReal_one, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hρε_int
        (Eventually.of_forall fun z => hρ_nn (t.1, z)),
      ENNReal.toReal_ofReal (integral_nonneg fun z => hρ_nn (t.1, z))] at h1
    exact h1.symm
  have hρδ_supp_KP (z : P) (hz : z ∉ KP) : ρ_δ δ (t.1, z) = 0 := hρδ_supp (t.1, z) hz
  have hρε_supp_KP (z : P) (hz : z ∉ KP) : ρ_ε (t.1, z) = 0 :=
    hρ_supp t.1 t.2 z fun hm => hz (Metric.closedBall_subset_closedBall (by linarith) hm)
  have hpt_t (z : P) : |ρ_δ δ (t.1, z) - ρ_ε (t.1, z)| ≤ η_pt := h_unif δ hδ t.1 t.2 z
  have h_w2 : wasserstein 2 ((ν_δ δ hδ_full t).map (WithLp.toLp 2)) ((ν_ε t).map (WithLp.toLp 2)) ≤
      ENNReal.ofReal η := by
    have heLp_to : (WithLp.toLp 2 : P → WithLp 2 P) = eLp := rfl
    have heLp_of : (WithLp.ofLp : WithLp 2 P → P) = eLp.symm := rfl
    have hmap_wd (r : P → ℝ) (hm : Measurable r) :
        (volume.withDensity (fun z => ENNReal.ofReal (r z))).map (WithLp.toLp 2) =
          (Measure.map (WithLp.toLp 2) volume).withDensity (fun w => ENNReal.ofReal (r (WithLp.ofLp w))) := by
      change (volume.withDensity (fun z => ENNReal.ofReal (r z))).map eLp =
        (Measure.map eLp volume).withDensity (fun w => ENNReal.ofReal (r (eLp.symm w)))
      refine Measure.ext fun s hs => ?_
      have hm_f : Measurable (s.indicator (fun w : WithLp 2 P => ENNReal.ofReal (r (eLp.symm w)))) :=
        (ENNReal.measurable_ofReal.comp (hm.comp eLp.symm.measurable)).indicator hs
      rw [Measure.map_apply eLp.measurable hs, withDensity_apply _ (hs.preimage eLp.measurable),
        withDensity_apply _ hs, ← lintegral_indicator (hs.preimage eLp.measurable),
        ← lintegral_indicator hs, lintegral_map hm_f eLp.measurable]
      refine lintegral_congr fun z => ?_
      by_cases hz : eLp z ∈ s <;> simp [hz]
    have h1_w : ((ν_δ δ hδ_full t).map (WithLp.toLp 2) : Measure (WithLp 2 P)) =
        (Measure.map (WithLp.toLp 2) volume).withDensity
          (fun w => ENNReal.ofReal (ρ_δ δ (t.1, WithLp.ofLp w))) := by
      change (ν_δ δ hδ_full t : Measure P).map (WithLp.toLp 2) = _
      rw [hν_δ_spec.1 t]
      exact hmap_wd _ hρδ_m
    have h2_w : ((ν_ε t).map (WithLp.toLp 2) : Measure (WithLp 2 P)) =
        (Measure.map (WithLp.toLp 2) volume).withDensity
          (fun w => ENNReal.ofReal (ρ_ε (t.1, WithLp.ofLp w))) := by
      change (ν_ε t : Measure P).map (WithLp.toLp 2) = _
      rw [hν_vol t]
      exact hmap_wd _ hρε_m
    have hsq_le := wasserstein_two_sq_le_two_lintegral_norm_sq_sub
      (Measure.map (WithLp.toLp 2) volume) ((ν_δ δ hδ_full t).map (WithLp.toLp 2)) ((ν_ε t).map (WithLp.toLp 2))
      (hρδ_m.comp eLp.symm.measurable) (hρε_m.comp eLp.symm.measurable)
      (Eventually.of_forall fun _ => hρδ_nn _) (Eventually.of_forall fun _ => hρ_nn _) h1_w h2_w
    have h_lin_le : (∫⁻ w : WithLp 2 P, ‖w‖ₑ ^ (2 : ℝ) *
        ENNReal.ofReal |ρ_δ δ (t.1, WithLp.ofLp w) - ρ_ε (t.1, WithLp.ofLp w)|
        ∂Measure.map (WithLp.toLp 2) volume) ≤
        ENNReal.ofReal (M_lp_val * η_pt * V_KP) := by
      have hm_lin : Measurable (fun w : WithLp 2 P => ‖w‖ₑ ^ (2 : ℝ) *
          ENNReal.ofReal |ρ_δ δ (t.1, WithLp.ofLp w) - ρ_ε (t.1, WithLp.ofLp w)|) :=
        ((continuous_eNorm (E := WithLp 2 P)).measurable.pow_const 2).mul
          (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
            ((hρδ_m.comp eLp.symm.measurable).sub (hρε_m.comp eLp.symm.measurable))))
      rw [heLp_to, lintegral_map hm_lin eLp.measurable]
      calc
        ∫⁻ z : P, ‖eLp z‖ₑ ^ (2 : ℝ) *
            ENNReal.ofReal |ρ_δ δ (t.1, (eLp z).ofLp) - ρ_ε (t.1, (eLp z).ofLp)|
            ≤ ∫⁻ z : P, KP.indicator (fun _ => ENNReal.ofReal (M_lp_val * η_pt)) z := by
          refine lintegral_mono fun z => ?_
          change ‖WithLp.toLp 2 z‖ₑ ^ (2 : ℝ) * ENNReal.ofReal |ρ_δ δ (t.1, z) - ρ_ε (t.1, z)| ≤ _
          by_cases hz : z ∈ KP
          · rw [Set.indicator_of_mem hz, ENNReal.rpow_two, ← ofReal_norm,
              ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            exact mul_le_mul (hM_lp_bd z hz) (hpt_t z) (abs_nonneg _) hM_lp_nn
          · rw [hρδ_supp_KP z hz, hρε_supp_KP z hz, sub_self, abs_zero, ENNReal.ofReal_zero, mul_zero]
            exact bot_le
        _ = ENNReal.ofReal (M_lp_val * η_pt) * volume KP := by
          rw [lintegral_indicator hKP.measurableSet, setLIntegral_const, mul_comm]
        _ = ENNReal.ofReal (M_lp_val * η_pt * V_KP) := by
          dsimp only [V_KP]
          rw [← ENNReal.ofReal_toReal (hKP.measure_lt_top.ne), ← Measure.real_def,
            ← ENNReal.ofReal_mul (mul_nonneg hM_lp_nn hη_pt_pos.le)]
    have h_sq_num : 2 * (M_lp_val * η_pt * V_KP) ≤ η ^ 2 := by
      have hη_le : η_pt ≤ η_w2 := (min_le_right _ _).trans (min_le_left _ _)
      have hV0 : 0 ≤ V_KP := ENNReal.toReal_nonneg
      calc
        2 * (M_lp_val * η_pt * V_KP) ≤ 2 * ((M_lp_val + 1) * η_w2 * (V_KP + 1)) := by
          gcongr <;> linarith
        _ = η ^ 2 := by dsimp only [η_w2]; field_simp
    have h_w2_sq : wasserstein 2 ((ν_δ δ hδ_full t).map (WithLp.toLp 2)) ((ν_ε t).map (WithLp.toLp 2)) ^ (2 : ℝ) ≤
        ENNReal.ofReal η ^ (2 : ℝ) := by
      refine hsq_le.trans ((mul_le_mul' le_rfl h_lin_le).trans ?_)
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ENNReal.rpow_two,
        ← ENNReal.ofReal_pow hη.le]
      exact ENNReal.ofReal_le_ofReal h_sq_num
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp h_w2_sq
  have hρδ_le_M : ∀ z : P, ρ_δ δ (t.1, z) ≤ M_P + 1 := fun z => by
    have h1 := (abs_le.mp (hpt_t z)).2
    have h2 : η_pt ≤ 1 := min_le_left _ _
    linarith [hρ_ε_le t z]
  have h_kl_P := klDiv_compact_uniform_close (η_log := η_P_log) (M_Φ := M_ΦP)
    hw_cont hw_pos hΦP_cont c₀ h_log_w
    (by linarith) hM_P_nn hρδ_m (fun z => hρδ_nn (t.1, z)) hρδ_int (hρδ_mass t.1 t.2)
    hρδ_supp_KP hρδ_le_M hρε_m (fun z => hρ_nn (t.1, z)) hρε_int hρε_mass hρε_supp_KP
    (fun z => (hρ_ε_le t z).trans (by linarith))
    (by rw [← hν_vol t, ← hμ_eq]; exact (hent_ε t).1) hη_pt_pos.le hpt_t
    (fun a ha b hb hab => (hdP_uc a ha b hb (by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hab.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        (by linarith))).le)
    (fun z hz => (hM_ΦP0 ⟨z, hz, rfl⟩).trans (le_max_left M_ΦP0 0))
  have h_kl_P_bnd : V_KP * (η_P_log + M_ΦP * η_pt) ≤ η := by
    have hV_KP0 : 0 ≤ V_KP := ENNReal.toReal_nonneg
    have h1 : V_KP * η_P_log ≤ η / 2 := by
      dsimp only [η_P_log]
      have : V_KP ≤ V_KP + 1 := by linarith
      calc
        V_KP * (η / (2 * (V_KP + 1))) ≤ (V_KP + 1) * (η / (2 * (V_KP + 1))) := by gcongr
        _ = η / 2 := by field_simp
    have h2 : V_KP * (M_ΦP * η_pt) ≤ η / 2 := by
      have h_le : η_pt ≤ η_P_lin :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hMP0 : 0 ≤ M_ΦP := le_max_right _ _
      calc
        V_KP * (M_ΦP * η_pt) ≤ (V_KP + 1) * ((M_ΦP + 1) * η_P_lin) := by gcongr <;> linarith
        _ = η / 2 := by dsimp only [η_P_lin]; field_simp
    linarith [mul_add V_KP η_P_log (M_ΦP * η_pt)]
  -- Marginal entropy on V
  let ρX_δ : V → ℝ := fun x => ∫ v : V, ρ_δ δ (t.1, (x, v))
  let ρX_ε : V → ℝ := fun x => ∫ v : V, ρ_ε (t.1, (x, v))
  let hKP_fst : ∀ {x v : V}, (x, v) ∈ KP → x ∈ KV := fun {x v} h => by
    rw [Metric.mem_closedBall, dist_zero_right] at h ⊢
    exact (norm_fst_le (x, v)).trans h
  let hKP_snd : ∀ {x v : V}, (x, v) ∈ KP → v ∈ KV := fun {x v} h => by
    rw [Metric.mem_closedBall, dist_zero_right] at h ⊢
    exact (norm_snd_le (x, v)).trans h
  have h_marg_props (r : P → ℝ) (hm : Measurable r) (hr_nn : ∀ z, 0 ≤ r z)
      (hi : Integrable r volume) (hmass : (∫ z, r z) = 1)
      (hsupp : ∀ z ∉ KP, r z = 0) :
      let rX := fun x : V => ∫ v : V, r (x, v)
      Measurable rX ∧ (∀ x, 0 ≤ rX x) ∧ Integrable rX volume ∧ (∫ x, rX x) = 1 ∧
        (∀ x ∉ KV, rX x = 0) ∧
        (volume.withDensity (fun z => ENNReal.ofReal (r z))).fst =
          volume.withDensity (fun x => ENNReal.ofReal (rX x)) := by
    intro rX
    have hi_prod : Integrable (fun q : V × V => r q) (volume.prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hi
    refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable,
      fun x => integral_nonneg fun v => hr_nn (x, v),
      hi_prod.integral_prod_left, ?_, fun x hx => ?_, ?_⟩
    · rw [← integral_prod _ hi_prod]
      simpa only [← Measure.volume_eq_prod] using hmass
    · exact integral_eq_zero_of_ae (Eventually.of_forall fun v => hsupp (x, v) fun hmem =>
        hx (hKP_fst hmem))
    · rw [Measure.volume_eq_prod V V, fst_withDensity_eq_withDensity_lintegral hm.ennreal_ofReal]
      refine withDensity_congr_ae ?_
      filter_upwards [hi_prod.prod_right_ae] with x hx
      dsimp only [rX]
      rw [← ofReal_integral_eq_lintegral_ofReal hx (Eventually.of_forall fun v => hr_nn (x, v))]
  have hmX_δ := h_marg_props (fun z => ρ_δ δ (t.1, z)) hρδ_m (fun z => hρδ_nn (t.1, z))
    hρδ_int (hρδ_mass t.1 t.2) hρδ_supp_KP
  have hmX_ε := h_marg_props (fun z => ρ_ε (t.1, z)) hρε_m (fun z => hρ_nn (t.1, z))
    hρε_int hρε_mass hρε_supp_KP
  have hptX (x : V) : |ρX_δ x - ρX_ε x| ≤ V_KV * η_pt := by
    have hi_x1 : Integrable (fun v : V => ρ_δ δ (t.1, (x, v))) volume := by
      have hc : Continuous (fun v : V => ρ_δ δ (t.1, (x, v))) :=
        hρδ_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      refine hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hKV fun v hv => ?_)
      by_contra hmem
      exact hv (hρδ_supp_KP (x, v) fun hmemP => hmem (hKP_snd hmemP))
    have hi_x2 : Integrable (fun v : V => ρ_ε (t.1, (x, v))) volume := by
      have hc : Continuous (fun v : V => ρ_ε (t.1, (x, v))) :=
        hρ_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      refine hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hKV fun v hv => ?_)
      by_contra hmem
      exact hv (hρε_supp_KP (x, v) fun hmemP => hmem (hKP_snd hmemP))
    dsimp only [ρX_δ, ρX_ε]
    rw [← integral_sub hi_x1 hi_x2]
    calc
      ‖∫ v : V, ρ_δ δ (t.1, (x, v)) - ρ_ε (t.1, (x, v))‖
          ≤ ∫ v : V, ‖ρ_δ δ (t.1, (x, v)) - ρ_ε (t.1, (x, v))‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ v : V, KV.indicator (fun _ => η_pt) v := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((integrableOn_const (measure_closedBall_lt_top (x := (0 : V)) (r := R₁ + 1)).ne).integrable_indicator
            hKV.measurableSet) (Eventually.of_forall fun v => ?_)
        by_cases hv : v ∈ KV
        · rw [Set.indicator_of_mem hv]; exact hpt_t (x, v)
        · have hvP : (x, v) ∉ KP := fun hmemP => hv (hKP_snd hmemP)
          change ‖ρ_δ δ (t.1, (x, v)) - ρ_ε (t.1, (x, v))‖ ≤ _
          rw [hρδ_supp_KP (x, v) hvP, hρε_supp_KP (x, v) hvP, sub_self, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => hη_pt_pos.le) v
      _ = V_KV * η_pt := by
        rw [integral_indicator hKV.measurableSet, setIntegral_const, smul_eq_mul]
  have hρXε_le_M : ∀ x : V, ρX_ε x ≤ M_V := fun x => by
    dsimp only [ρX_ε]
    calc
      ∫ v : V, ρ_ε (t.1, (x, v)) ≤ ∫ v : V, KV.indicator (fun _ => M_P) v := by
        have hi_x2 : Integrable (fun v : V => ρ_ε (t.1, (x, v))) volume := by
          have hc : Continuous (fun v : V => ρ_ε (t.1, (x, v))) :=
            hρ_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
          refine hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hKV fun v hv => ?_)
          by_contra hmem
          exact hv (hρε_supp_KP (x, v) fun hmemP => hmem (hKP_snd hmemP))
        refine integral_mono hi_x2
          ((integrableOn_const (measure_closedBall_lt_top (x := (0 : V)) (r := R₁ + 1)).ne).integrable_indicator
            hKV.measurableSet) fun v => ?_
        by_cases hv : v ∈ KV
        · rw [Set.indicator_of_mem hv]; exact hρ_ε_le t (x, v)
        · have hvP : (x, v) ∉ KP := fun hmemP => hv (hKP_snd hmemP)
          change ρ_ε (t.1, (x, v)) ≤ _
          rw [hρε_supp_KP (x, v) hvP]
          exact Set.indicator_nonneg (fun _ _ => hM_P_nn) v
      _ = M_V := by
        rw [integral_indicator hKV.measurableSet, setIntegral_const, smul_eq_mul]
  have hρXδ_le_M : ∀ x : V, ρX_δ x ≤ M_V + 1 := fun x => by
    have hV0 : 0 ≤ V_KV := ENNReal.toReal_nonneg
    have h_le_1 : η_pt ≤ 1 / (V_KV + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have h_diff_1 : V_KV * η_pt ≤ 1 := by
      calc
        V_KV * η_pt ≤ (V_KV + 1) * (1 / (V_KV + 1)) := by gcongr; linarith
        _ = 1 := by field_simp
    have h1 := (abs_le.mp ((hptX x).trans h_diff_1)).2
    linarith [hρXε_le_M x]
  have h_kl_V := klDiv_compact_uniform_close (η_log := η_V_log) (M_Φ := M_U)
    hwX_cont hwX_pos hU.continuous cX₀ h_log_wX
    (by linarith) hM_V_nn hmX_δ.1 hmX_δ.2.1 hmX_δ.2.2.1 hmX_δ.2.2.2.1 hmX_δ.2.2.2.2.1
    hρXδ_le_M hmX_ε.1 hmX_ε.2.1 hmX_ε.2.2.1 hmX_ε.2.2.2.1 hmX_ε.2.2.2.2.1
    (fun x => (hρXε_le_M x).trans (by linarith))
    (by rw [← hmX_ε.2.2.2.2.2, ← hν_vol t, ← hμX_eq]; exact (hent_ε t).2)
    (mul_nonneg ENNReal.toReal_nonneg hη_pt_pos.le) hptX
    (fun a ha b hb hab => (hdV_uc a ha b hb (by
      rw [Real.dist_eq]
      have h_le_log : η_pt ≤ dV_log / (2 * (V_KV + 1)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      have hV0 : 0 ≤ V_KV := ENNReal.toReal_nonneg
      calc
        |a - b| ≤ V_KV * η_pt := hab
        _ ≤ (V_KV + 1) * (dV_log / (2 * (V_KV + 1))) := by gcongr; linarith
        _ = dV_log / 2 := by field_simp
        _ < dV_log := by linarith)).le)
    (fun x hx => (hM_U0 ⟨x, hx, rfl⟩).trans (le_max_left M_U0 0))
  have h_kl_V_bnd : V_KV * (η_V_log + M_U * (V_KV * η_pt)) ≤ η := by
    have hV0 : 0 ≤ V_KV := ENNReal.toReal_nonneg
    have hMU0 : 0 ≤ M_U := le_max_right _ _
    have h1 : V_KV * η_V_log ≤ η / 2 := by
      dsimp only [η_V_log]
      calc
        V_KV * (η / (2 * (V_KV + 1))) ≤ (V_KV + 1) * (η / (2 * (V_KV + 1))) := by gcongr; linarith
        _ = η / 2 := by field_simp
    have h2 : V_KV * (M_U * (V_KV * η_pt)) ≤ η / 2 := by
      have h_le : η_pt ≤ η_V_lin :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
      calc
        V_KV * (M_U * (V_KV * η_pt)) ≤ (V_KV + 1) * ((M_U + 1) * ((V_KV + 1) * η_V_lin)) := by
          gcongr <;> linarith
        _ = η / 2 := by dsimp only [η_V_lin]; field_simp
    linarith [mul_add V_KV η_V_log (M_U * (V_KV * η_pt))]
  have hklP_ne : klDiv (ν_δ δ hδ_full t : Measure P)
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)) ≠ ⊤ := by
    rw [hν_δ_spec.1 t, hμ_eq]
    exact h_kl_P.1
  have hklP_le : |(klDiv (ν_δ δ hδ_full t : Measure P)
      ((gibbsMeasure volume U hZ).prod (stdGaussian V))).toReal -
      (klDiv (ν_ε t : Measure P) ((gibbsMeasure volume U hZ).prod (stdGaussian V))).toReal| ≤ η := by
    rw [hν_δ_spec.1 t, hν_vol t, hμ_eq]
    exact h_kl_P.2.trans h_kl_P_bnd
  have hklV_ne : klDiv ((ν_δ δ hδ_full t : Measure P).fst) (gibbsMeasure volume U hZ) ≠ ⊤ := by
    rw [hν_δ_spec.1 t, hmX_δ.2.2.2.2.2, hμX_eq]
    exact h_kl_V.1
  have hklV_le : |(klDiv ((ν_δ δ hδ_full t : Measure P).fst) (gibbsMeasure volume U hZ)).toReal -
      (klDiv ((ν_ε t : Measure P).fst) (gibbsMeasure volume U hZ)).toReal| ≤ η := by
    rw [hν_δ_spec.1 t, hν_vol t, hmX_δ.2.2.2.2.2, hmX_ε.2.2.2.2.2, hμX_eq]
    exact h_kl_V.2.trans h_kl_V_bnd
  exact ⟨h_w2, hklP_ne, hklP_le, hklV_ne, hklV_le⟩

private theorem quadraticAction_smul_eq {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (B : V) :
    quadraticAction (c * r).toNNReal (c • B) = ENNReal.ofReal c * quadraticAction r.toNNReal B := by
  by_cases hc0 : c = 0
  · subst hc0; simp [quadraticAction_zero]
  have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  by_cases hr0 : r = 0
  · subst hr0
    by_cases hB : B = 0
    · subst hB; simp [quadraticAction_zero]
    · have hcB : c • B ≠ 0 := fun h => (smul_eq_zero.mp h).elim hc0 hB
      rw [mul_zero, Real.toNNReal_zero,
        quadraticAction_eq_top_iff.mpr ⟨rfl, hcB⟩,
        quadraticAction_eq_top_iff.mpr ⟨rfl, hB⟩,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
  unfold quadraticAction
  let c_nn : ℝ≥0 := ⟨c, hc⟩
  let r_nn : ℝ≥0 := ⟨r, hr⟩
  have hcr : (c * r).toNNReal = c_nn * r_nn := by
    ext; exact Real.coe_toNNReal _ (mul_nonneg hc hr)
  have hr_eq : r.toNNReal = r_nn := by ext; exact Real.coe_toNNReal _ hr
  rw [ENNReal.ofReal_eq_coe_nnreal hc, hcr, hr_eq, ENNReal.coe_mul, nnNorm_smul,
    Real.nnNorm_of_nonneg hc, ENNReal.coe_mul, mul_pow]
  have hc_ne : (c_nn : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr fun h => hc0 (congrArg NNReal.toReal h)
  calc
    ((c_nn : ℝ≥0∞) ^ 2 * (‖B‖₊ : ℝ≥0∞) ^ 2) / ((c_nn : ℝ≥0∞) * (r_nn : ℝ≥0∞)) =
        ((c_nn : ℝ≥0∞) * ((c_nn : ℝ≥0∞) * (‖B‖₊ : ℝ≥0∞) ^ 2)) / ((c_nn : ℝ≥0∞) * (r_nn : ℝ≥0∞)) := by
      rw [sq, mul_assoc]
    _ = ((c_nn : ℝ≥0∞) * (‖B‖₊ : ℝ≥0∞) ^ 2) / (r_nn : ℝ≥0∞) :=
      ENNReal.mul_div_mul_left _ _ hc_ne ENNReal.coe_ne_top
    _ = (c_nn : ℝ≥0∞) * ((‖B‖₊ : ℝ≥0∞) ^ 2 / (r_nn : ℝ≥0∞)) := (mul_div_assoc' _ _ _).symm

private theorem lintegral_time_kernel_action_le
    (ν_t : Measure ℝ) [SFinite ν_t] (hν_t_le : ν_t ≤ volume)
    (ζ_δ : ℝ → ℝ) (hζ_cont : Continuous ζ_δ) (hζ_supp : HasCompactSupport ζ_δ)
    (hζ_nn : ∀ s, 0 ≤ ζ_δ s) (hζ_mass : (∫ s, ζ_δ s) = 1)
    (g : ℝ → P → ℝ≥0∞) (hm_g : Measurable (Function.uncurry g)) :
    (∫⁻ p : Z, (∫⁻ τ : ℝ, ENNReal.ofReal (ζ_δ (p.1 - τ)) * g τ p.2 ∂ν_t) ∂(ν_t.prod volume)) ≤
      ∫⁻ p : Z, g p.1 p.2 ∂(ν_t.prod volume) := by
  have hm_kern : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (ζ_δ (q.1 - q.2))) :=
    ENNReal.measurable_ofReal.comp (hζ_cont.comp (continuous_fst.sub continuous_snd)).measurable
  have hm_t_zτ (t : ℝ) : Measurable (fun q : P × ℝ => ENNReal.ofReal (ζ_δ (t - q.2)) * g q.2 q.1) :=
    (ENNReal.measurable_ofReal.comp ((hζ_cont.comp (continuous_const.sub continuous_id)).measurable.comp
      measurable_snd)).mul (hm_g.comp (measurable_snd.prodMk measurable_fst))
  have hm_tτ_z : Measurable (fun q : (ℝ × ℝ) × P => ENNReal.ofReal (ζ_δ (q.1.1 - q.1.2)) * g q.1.2 q.2) :=
    (hm_kern.comp measurable_fst).mul (hm_g.comp (measurable_fst.snd.prodMk measurable_snd))
  have hm_τ_tz' (τ : ℝ) : Measurable (fun q : ℝ × P => ENNReal.ofReal (ζ_δ (q.1 - τ)) * g τ q.2) :=
    (ENNReal.measurable_ofReal.comp
      ((hζ_cont.comp (continuous_id.sub continuous_const)).measurable.comp measurable_fst)).mul
      (hm_g.comp (measurable_const.prodMk measurable_snd))
  calc
    (∫⁻ p : Z, (∫⁻ τ : ℝ, ENNReal.ofReal (ζ_δ (p.1 - τ)) * g τ p.2 ∂ν_t) ∂(ν_t.prod volume))
        = ∫⁻ t : ℝ, (∫⁻ z : P, (∫⁻ τ : ℝ, ENNReal.ofReal (ζ_δ (t - τ)) * g τ z ∂ν_t) ∂volume) ∂ν_t := by
      refine lintegral_prod _ ?_
      have hm_zτ_fn : Measurable (fun q : Z × ℝ => ENNReal.ofReal (ζ_δ (q.1.1 - q.2)) * g q.2 q.1.2) :=
        (ENNReal.measurable_ofReal.comp ((hζ_cont.comp (continuous_fst.sub continuous_snd)).measurable.comp
          (measurable_fst.fst.prodMk measurable_snd))).mul
          (hm_g.comp (measurable_snd.prodMk measurable_fst.snd))
      exact hm_zτ_fn.lintegral_prod_right'.aemeasurable
    _ = ∫⁻ t : ℝ, (∫⁻ τ : ℝ, (∫⁻ z : P, ENNReal.ofReal (ζ_δ (t - τ)) * g τ z ∂volume) ∂ν_t) ∂ν_t := by
      refine lintegral_congr fun t =>
        (lintegral_prod _ (hm_t_zτ t).aemeasurable).symm.trans
          (lintegral_prod_symm _ (hm_t_zτ t).aemeasurable)
    _ = ∫⁻ τ : ℝ, (∫⁻ t : ℝ, (∫⁻ z : P, ENNReal.ofReal (ζ_δ (t - τ)) * g τ z ∂volume) ∂ν_t) ∂ν_t := by
      have hm_τ_tz : Measurable (fun q : ℝ × ℝ => ∫⁻ z : P, ENNReal.ofReal (ζ_δ (q.1 - q.2)) * g q.2 z ∂volume) :=
        hm_tτ_z.lintegral_prod_right'
      exact (lintegral_prod _ hm_τ_tz.aemeasurable).symm.trans
        (lintegral_prod_symm _ hm_τ_tz.aemeasurable)
    _ = ∫⁻ τ : ℝ, (∫⁻ z : P, (∫⁻ t : ℝ, ENNReal.ofReal (ζ_δ (t - τ)) * g τ z ∂ν_t) ∂volume) ∂ν_t := by
      refine lintegral_congr fun τ =>
        (lintegral_prod _ (hm_τ_tz' τ).aemeasurable).symm.trans
          (lintegral_prod_symm _ (hm_τ_tz' τ).aemeasurable)
    _ ≤ ∫⁻ τ : ℝ, (∫⁻ z : P, g τ z ∂volume) ∂ν_t := by
      refine lintegral_mono fun τ => lintegral_mono fun z => ?_
      have hm_t : Measurable (fun t : ℝ => ENNReal.ofReal (ζ_δ (t - τ))) :=
        ENNReal.measurable_ofReal.comp (hζ_cont.comp (continuous_id.sub continuous_const)).measurable
      rw [lintegral_mul_const _ hm_t]
      have h_int_one : (∫⁻ t : ℝ, ENNReal.ofReal (ζ_δ (t - τ)) ∂ν_t) ≤ 1 := by
        calc
          ∫⁻ t : ℝ, ENNReal.ofReal (ζ_δ (t - τ)) ∂ν_t
              ≤ ∫⁻ t : ℝ, ENNReal.ofReal (ζ_δ (t - τ)) ∂volume := lintegral_mono' hν_t_le le_rfl
          _ = ENNReal.ofReal (∫ t : ℝ, ζ_δ (t - τ)) := by
            have h_i_ζ : Integrable (fun t : ℝ => ζ_δ (t - τ)) volume :=
              ((hζ_cont.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
                (hζ_supp.comp_isClosedEmbedding (Homeomorph.subRight τ).isClosedEmbedding))
            exact (ofReal_integral_eq_lintegral_ofReal h_i_ζ
              (Eventually.of_forall fun _ => hζ_nn _)).symm
          _ = 1 := by
            rw [integral_sub_right_eq_self ζ_δ τ, hζ_mass, ENNReal.ofReal_one]
      simpa only [one_mul] using mul_le_mul' h_int_one le_rfl
    _ = ∫⁻ p : Z, g p.1 p.2 ∂(ν_t.prod volume) := (lintegral_prod _ hm_g.aemeasurable).symm

private theorem time_mollify_action_le
    {T δ₀ δ : ℝ} (hδ₀ : 0 < δ₀) (hδ : δ ∈ Ioc 0 (δ₀ / 2))
    {Φ : ℝ × P → P} (ρ_ε : Z → ℝ) (F_ε : Z → V)
    (hρ_cont : Continuous ρ_ε) (hρ_nn : ∀ p, 0 ≤ ρ_ε p)
    (hF_i : Integrable F_ε (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume))
    (hρ_ext_cont : Continuous (extendedDensity T Φ ρ_ε))
    (hρ_ext_nn : ∀ p, 0 ≤ extendedDensity T Φ ρ_ε p)
    (hρ_ext_eq : ∀ t ∈ Icc 0 T, ∀ z : P, extendedDensity T Φ ρ_ε (t, z) = ρ_ε (t, z)) :
    let ζ_δ := scaledTimeKernel compactRecoveryTimeKernel δ
    let ρ_δ := timeMollifyDensity ζ_δ δ₀ T (extendedDensity T Φ ρ_ε)
    let F_δ := timeMollifyField ζ_δ T F_ε
    (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F_δ p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_δ p)) ≤
      ∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F_ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε p) := by
  intro ζ_δ ρ_δ F_δ
  have hζ := compactRecoveryTimeKernel_props
  have hζδ := scaledTimeKernel_props hζ.1 hζ.2.1 hζ.2.2.1 hζ.2.2.2.1 hζ.2.2.2.2.1
    hζ.2.2.2.2.2 hδ.1
  let ν_t : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_st : Measure Z := ν_t.prod volume
  have h_st_eq : (volume : Measure Z).restrict (Ioo 0 T ×ˢ (univ : Set P)) = μ_st :=
    (prod_volume_restrict_Ioo 0 T).symm
  rw [h_st_eq]
  have hF₀ := hF_i.aestronglyMeasurable
  let F₀ : Z → V := hF₀.mk F_ε
  have hF₀_m : Measurable F₀ := hF₀.stronglyMeasurable_mk.measurable
  have hF_ae : F_ε =ᵐ[μ_st] F₀ := hF₀.ae_eq_mk
  have h_swap_i : Integrable (fun q : P × ℝ => F_ε (q.2, q.1))
      ((volume : Measure P).prod ν_t) := hF_i.swap
  have h_slice : ∀ᵐ z : P ∂volume, Integrable (fun τ : ℝ => F_ε (τ, z)) ν_t :=
    ((integrable_prod_iff h_swap_i.aestronglyMeasurable).mp h_swap_i).1
  have h_slice_F₀ : ∀ᵐ z : P ∂volume, (fun τ : ℝ => F_ε (τ, z)) =ᵐ[ν_t] fun τ => F₀ (τ, z) := by
    have h_ae' : (fun q : P × ℝ => F_ε (q.2, q.1)) =ᵐ[(volume : Measure P).prod ν_t]
        fun q => F₀ (q.2, q.1) :=
      (Measure.measurePreserving_swap (μ := volume) (ν := ν_t)).quasiMeasurePreserving.ae hF_ae
    exact Measure.ae_ae_of_ae_prod h_ae'
  have hρδ_nn (p : Z) : 0 ≤ ρ_δ p :=
    setIntegral_nonneg measurableSet_Ioo fun τ _ => mul_nonneg (hζδ.2.2.1 _) (hρ_ext_nn _)
  have h_pt_bound (t : ℝ) (_ht : t ∈ Ioo 0 T) (z : P)
      (h_sl_i : Integrable (fun τ : ℝ => F_ε (τ, z)) ν_t)
      (h_sl_eq : (fun τ : ℝ => F_ε (τ, z)) =ᵐ[ν_t] fun τ => F₀ (τ, z)) :
      quadraticAction (ρ_δ (t, z)).toNNReal (F_δ (t, z)) ≤
        ∫⁻ τ in Ioo 0 T, ENNReal.ofReal (ζ_δ (t - τ)) *
          quadraticAction (ρ_ε (τ, z)).toNNReal (F₀ (τ, z)) := by
    have h_sub : Ioo 0 T ⊆ Ioo (-δ₀) (T + δ₀) := fun τ hτ =>
      ⟨by linarith [hτ.1, hδ₀], by linarith [hτ.2, hδ₀]⟩
    have hr_cont : Continuous (fun τ : ℝ => ζ_δ (t - τ) * ρ_ε (τ, z)) :=
      (hζδ.1.continuous.comp (continuous_const.sub continuous_id)).mul
        (hρ_cont.comp (continuous_id.prodMk continuous_const))
    have hr_i : Integrable (fun τ : ℝ => ζ_δ (t - τ) * ρ_ε (τ, z)) ν_t :=
      hr_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hr_nn : ∀ᵐ τ ∂ν_t, 0 ≤ ζ_δ (t - τ) * ρ_ε (τ, z) :=
      Eventually.of_forall fun τ => mul_nonneg (hζδ.2.2.1 _) (hρ_nn _)
    have h_int_r_le : (∫ τ : ℝ, ζ_δ (t - τ) * ρ_ε (τ, z) ∂ν_t) ≤ ρ_δ (t, z) := by
      have h_eq_ext : (∫ τ : ℝ, ζ_δ (t - τ) * ρ_ε (τ, z) ∂ν_t) =
          ∫ τ in Ioo 0 T, ζ_δ (t - τ) * extendedDensity T Φ ρ_ε (τ, z) := by
        refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun τ hτ => ?_)
        rw [hρ_ext_eq τ (Ioo_subset_Icc_self hτ) z]
      have h_full_i : IntegrableOn (fun τ : ℝ => ζ_δ (t - τ) * extendedDensity T Φ ρ_ε (τ, z))
          (Ioo (-δ₀) (T + δ₀)) :=
        ((hζδ.1.continuous.comp (continuous_const.sub continuous_id)).mul
          (hρ_ext_cont.comp (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      rw [h_eq_ext]
      exact setIntegral_mono_set h_full_i
        (Eventually.of_forall fun τ => mul_nonneg (hζδ.2.2.1 _) (hρ_ext_nn _))
        (Eventually.of_forall fun _ h => h_sub h)
    have hB_aem : AEStronglyMeasurable (fun τ : ℝ => ζ_δ (t - τ) • F_ε (τ, z)) ν_t :=
      (hζδ.1.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
        h_sl_i.aestronglyMeasurable
    have h_qa_mono : quadraticAction (ρ_δ (t, z)).toNNReal (F_δ (t, z)) ≤
        quadraticAction (∫ τ : ℝ, ζ_δ (t - τ) * ρ_ε (τ, z) ∂ν_t).toNNReal (F_δ (t, z)) := by
      unfold quadraticAction
      exact ENNReal.div_le_div_left (ENNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal h_int_r_le)) _
    refine h_qa_mono.trans ?_
    dsimp only [F_δ, timeMollifyField]
    refine (quadraticAction_integral_le_lintegral hr_i hr_nn hB_aem).trans ?_
    refine (lintegral_congr_ae ?_).le
    filter_upwards [h_sl_eq] with τ hτ_eq
    rw [hτ_eq, quadraticAction_smul_eq (hζδ.2.2.1 _) (hρ_nn _)]
  have h_rew_qa (r : Z → ℝ) (hrn : ∀ p, 0 ≤ r p) (B : Z → V) (p : Z) :
      (‖B p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (r p) = quadraticAction (r p).toNNReal (B p) := by
    unfold quadraticAction
    conv_lhs => rw [← Real.coe_toNNReal (r p) (hrn p), ENNReal.ofReal_coe_nnreal]
  simp_rw [h_rew_qa _ hρδ_nn F_δ, h_rew_qa _ hρ_nn F_ε]
  have h_ae_eps : (fun p : Z => quadraticAction (ρ_ε p).toNNReal (F_ε p)) =ᵐ[μ_st]
      fun p => quadraticAction (ρ_ε p).toNNReal (F₀ p) :=
    hF_ae.mono fun p hp => by simp only [hp]
  rw [lintegral_congr_ae h_ae_eps]
  have h_mono_st : (∫⁻ p : Z, quadraticAction (ρ_δ p).toNNReal (F_δ p) ∂μ_st) ≤
      ∫⁻ p : Z, (∫⁻ τ : ℝ, ENNReal.ofReal (ζ_δ (p.1 - τ)) *
        quadraticAction (ρ_ε (τ, p.2)).toNNReal (F₀ (τ, p.2)) ∂ν_t) ∂μ_st := by
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo),
      Measure.quasiMeasurePreserving_snd.ae (h_slice.and h_slice_F₀)] with p hp1 ⟨hsl_i, hsl_eq⟩
    exact h_pt_bound p.1 hp1 p.2 hsl_i hsl_eq
  refine h_mono_st.trans ?_
  let g : ℝ → P → ℝ≥0∞ := fun τ z => quadraticAction (ρ_ε (τ, z)).toNNReal (F₀ (τ, z))
  have hm_g : Measurable (Function.uncurry g) := by
    have h_eq : Function.uncurry g =
        fun p : Z => (‖F₀ p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε p) := by
      ext p
      dsimp only [Function.uncurry, g, quadraticAction]
      conv_rhs => rw [← Real.coe_toNNReal (ρ_ε p) (hρ_nn p), ENNReal.ofReal_coe_nnreal]
    rw [h_eq]
    exact ((continuous_nnNorm.measurable.comp hF₀_m).coe_nnreal_ennreal.pow_const 2).div
      (ENNReal.measurable_ofReal.comp hρ_cont.measurable)
  exact lintegral_time_kernel_action_le ν_t Measure.restrict_le_self ζ_δ hζδ.1.continuous
    hζδ.2.1 hζδ.2.2.1 hζδ.2.2.2.1 g hm_g

private theorem time_mollify_field_L1_tendsto
    {T δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (F_ε : Z → V)
    (hF_i : Integrable F_ε (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume))
    (hFδ_cont : ∀ δ ∈ Ioc 0 (δ₀ / 2),
      Continuous (timeMollifyField (scaledTimeKernel compactRecoveryTimeKernel δ) T F_ε)) :
    Tendsto (fun δ : ℝ => ∫ p in Ioo 0 T ×ˢ (univ : Set P),
      ‖timeMollifyField (scaledTimeKernel compactRecoveryTimeKernel δ) T F_ε p - F_ε p‖)
      (𝓝[>] 0) (𝓝 0) := by
  let F_ext := extendedField T F_ε
  have hF_ext_vol : Integrable F_ext volume := by
    have h_ind : F_ext = (Ioo 0 T ×ˢ (univ : Set P)).indicator F_ε := by
      ext p; simp [F_ext, extendedField, Set.indicator_apply]
    rw [h_ind]
    have hF_on : IntegrableOn F_ε (Ioo 0 T ×ˢ (univ : Set P)) volume := by
      rw [IntegrableOn, ← prod_volume_restrict_Ioo 0 T]; exact hF_i
    exact IntegrableOn.integrable_indicator hF_on (measurableSet_Ioo.prod MeasurableSet.univ)
  have h_trans_s : Tendsto (fun s : ℝ => ∫ p : Z, ‖F_ext (p.1 - s, p.2) - F_ext p‖) (𝓝 0) (𝓝 0) := by
    have h_sh_mp (s : ℝ) : MeasurePreserving (fun p : Z => (p.1 - s, p.2)) volume volume := by
      rw [Measure.volume_eq_prod (α := ℝ) (β := P)]
      exact (measurePreserving_sub_right (volume : Measure ℝ) s).prod (MeasurePreserving.id _)
    have h_swap_ext : Integrable (fun q : P × ℝ => F_ext (q.2, q.1)) ((volume : Measure P).prod volume) := by
      have h_vol : (volume : Measure Z) = (volume : Measure ℝ).prod volume := Measure.volume_eq_prod ℝ P
      exact (h_vol ▸ hF_ext_vol).swap
    have h_slice_z : ∀ᵐ z : P ∂volume, Integrable (fun τ : ℝ => F_ext (τ, z)) volume :=
      ((integrable_prod_iff h_swap_ext.aestronglyMeasurable).mp h_swap_ext).1
    have h_diff_vol (s : ℝ) : Integrable (fun p : Z => ‖F_ext (p.1 - s, p.2) - F_ext p‖) volume := by
      let e_sh : Z ≃ᵐ Z := ((Homeomorph.subRight s).prodCongr (Homeomorph.refl P)).toMeasurableEquiv
      have h_sh : Integrable (fun p : Z => F_ext (p.1 - s, p.2)) volume :=
        (h_sh_mp s).integrable_comp_emb e_sh.measurableEmbedding |>.mpr hF_ext_vol
      exact (h_sh.sub hF_ext_vol).norm
    let F_dom : ℝ → P → ℝ := fun s z => ∫ τ : ℝ, ‖F_ext (τ - s, z) - F_ext (τ, z)‖
    let bound : P → ℝ := fun z => 2 * ∫ τ : ℝ, ‖F_ext (τ, z)‖
    have h_int_swap (s : ℝ) : Integrable (fun q : P × ℝ => ‖F_ext (q.2 - s, q.1) - F_ext (q.2, q.1)‖)
        ((volume : Measure P).prod volume) := by
      have h_vol : (volume : Measure Z) = (volume : Measure ℝ).prod volume := Measure.volume_eq_prod ℝ P
      exact (h_vol ▸ h_diff_vol s).swap
    have h_bound_int : Integrable bound volume :=
      h_swap_ext.norm.integral_prod_left.const_mul 2
    have h_lim_z : ∀ᵐ z : P ∂volume, Tendsto (fun s : ℝ => F_dom s z) (𝓝 0) (𝓝 0) := by
      filter_upwards [h_slice_z] with z hz_i
      let : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
      let u : Lp V 1 (volume : Measure ℝ) := hz_i.toL1 (fun τ => F_ext (τ, z))
      have hcont : Continuous (fun s : ℝ => DomAddAct.mk (-s) +ᵥ u) :=
        (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const
      have hconv : Tendsto (fun s : ℝ => DomAddAct.mk (-s) +ᵥ u) (𝓝 0) (𝓝 u) := by
        simpa only [neg_zero, DomAddAct.mk_zero, zero_vadd] using hcont.tendsto 0
      have heq (s : ℝ) : ‖(DomAddAct.mk (-s) +ᵥ u) - u‖ = F_dom s z := by
        rw [L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        have hshift : (fun τ : ℝ => u (τ - s)) =ᵐ[volume] fun τ => F_ext (τ - s, z) :=
          (measurePreserving_sub_right (volume : Measure ℝ) s).quasiMeasurePreserving.ae hz_i.coeFn_toL1
        filter_upwards [Lp.coeFn_sub (DomAddAct.mk (-s) +ᵥ u) u,
          DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-s)) u, hz_i.coeFn_toL1, hshift] with τ hsub htr hup hsh
        rw [hsub, Pi.sub_apply, hup]
        congr 1
        rw [htr]
        simpa only [Equiv.symm_apply_apply, vadd_eq_add, sub_eq_add_neg, add_comm] using
          congrArg (fun w : V => w - F_ext (τ, z)) hsh
      exact (tendsto_iff_norm_sub_tendsto_zero.mp hconv).congr heq
    have h_dct : Tendsto (fun s : ℝ => ∫ z : P, F_dom s z) (𝓝 0) (𝓝 (∫ _ : P, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence bound
        (Eventually.of_forall fun s => (h_int_swap s).integral_prod_left.aestronglyMeasurable)
        (Eventually.of_forall fun s => ?_) h_bound_int h_lim_z
      filter_upwards [h_slice_z] with z hz_i
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hz_sh : Integrable (fun τ : ℝ => F_ext (τ - s, z)) volume := by
        change Integrable ((fun τ => F_ext (τ, z)) ∘ (fun τ => τ - s)) volume
        exact (measurePreserving_sub_right (volume : Measure ℝ) s).integrable_comp_emb
          (Homeomorph.subRight s).measurableEmbedding |>.mpr hz_i
      calc
        ∫ τ : ℝ, ‖F_ext (τ - s, z) - F_ext (τ, z)‖
            ≤ ∫ τ : ℝ, (‖F_ext (τ - s, z)‖ + ‖F_ext (τ, z)‖) :=
          integral_mono (hz_sh.sub hz_i).norm (hz_sh.norm.add hz_i.norm) fun τ => norm_sub_le _ _
        _ = (∫ τ : ℝ, ‖F_ext (τ - s, z)‖) + ∫ τ : ℝ, ‖F_ext (τ, z)‖ :=
          integral_add hz_sh.norm hz_i.norm
        _ = 2 * ∫ τ : ℝ, ‖F_ext (τ, z)‖ := by
          rw [integral_sub_right_eq_self (fun τ => ‖F_ext (τ, z)‖) s, two_mul]
    rw [integral_zero] at h_dct
    refine h_dct.congr fun s => ?_
    rw [Measure.volume_eq_prod (α := ℝ) (β := P)]
    exact (integral_prod_symm (fun p : Z => ‖F_ext (p.1 - s, p.2) - F_ext p‖)
      (Measure.volume_eq_prod ℝ P ▸ h_diff_vol s)).symm
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨r₀, hr₀, h_r0⟩ := Metric.tendsto_nhds_nhds.mp h_trans_s (η / 2) (by positivity)
  let δ₁ : ℝ := min (r₀ / 2) (δ₀ / 4)
  refine ⟨δ₁, by positivity, fun δ hδ_gt hδ_dist => ?_⟩
  rw [Real.dist_eq, sub_zero] at hδ_dist ⊢
  have hδ_half : δ ∈ Ioc 0 (δ₀ / 2) :=
    ⟨hδ_gt, by linarith [(le_abs_self δ).trans hδ_dist.le, min_le_right (r₀ / 2) (δ₀ / 4)]⟩
  let ζ_δ := scaledTimeKernel compactRecoveryTimeKernel δ
  let F_δ := timeMollifyField ζ_δ T F_ε
  have hζ := compactRecoveryTimeKernel_props
  have hζδ := scaledTimeKernel_props hζ.1 hζ.2.1 hζ.2.2.1 hζ.2.2.2.1 hζ.2.2.2.2.1
    hζ.2.2.2.2.2 hδ_gt
  have hζ_out (s : ℝ) (hs : δ < |s|) : ζ_δ s = 0 := by
    by_contra hnz; exact hs.not_ge (hζδ.2.2.2.2.2 s hnz)
  have h_nn_int : 0 ≤ ∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖F_δ p - F_ε p‖ :=
    setIntegral_nonneg (measurableSet_Ioo.prod MeasurableSet.univ) fun _ _ => norm_nonneg _
  rw [abs_of_nonneg h_nn_int]
  have hδ_lt_r0 : δ < r₀ := by
    have := (abs_of_pos hδ_gt ▸ hδ_dist).trans_le (min_le_left _ _)
    linarith
  have hF_ext_slice : ∀ᵐ p : Z ∂(volume : Measure Z), Integrable (fun τ : ℝ => F_ext (τ, p.2)) volume := by
    have h_swap : Integrable (fun q : P × ℝ => F_ext (q.2, q.1)) ((volume : Measure P).prod volume) := by
      have : (volume : Measure Z) = (volume : Measure ℝ).prod volume := Measure.volume_eq_prod ℝ P
      exact (this ▸ hF_ext_vol).swap
    have h_p := ((integrable_prod_iff h_swap.aestronglyMeasurable).mp h_swap).1
    rw [Measure.volume_eq_prod (α := ℝ) (β := P)]
    exact Measure.quasiMeasurePreserving_snd.ae h_p
  let ν_s : Measure ℝ := (volume : Measure ℝ).restrict (Metric.closedBall (0 : ℝ) δ)
  have hνs_fin : IsFiniteMeasure ν_s :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact (isCompact_closedBall (0 : ℝ) δ).measure_lt_top⟩
  let D : Z × ℝ → ℝ := fun q => ζ_δ q.2 * ‖F_ext (q.1.1 - q.2, q.1.2) - F_ext q.1‖
  have h_shear_mp (r : ℝ) : MeasurePreserving (fun p : Z => (p.1 - r, p.2)) volume volume := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := P)]
    exact (measurePreserving_sub_right (volume : Measure ℝ) r).prod (MeasurePreserving.id _)
  let e_shear (r : ℝ) : Z ≃ᵐ Z :=
    ((Homeomorph.subRight r).prodCongr (Homeomorph.refl P)).toMeasurableEquiv
  have hD_int : Integrable D ((volume : Measure Z).prod ν_s) := by
    let shearFn : Z × ℝ → Z := fun q => (q.1.1 - q.2, q.1.2)
    have h_shear_c : Continuous shearFn := (continuous_fst.fst.sub continuous_snd).prodMk continuous_fst.snd
    have h_qmp : QuasiMeasurePreserving shearFn ((volume : Measure Z).prod ν_s) volume := by
      refine ⟨h_shear_c.measurable.aemeasurable, ?_⟩
      intro t ht0
      obtain ⟨u, htu, hu, hu0⟩ := exists_measurable_superset_of_null ht0
      have h_map_u : Measure.map shearFn ((volume : Measure Z).prod ν_s) u = 0 := by
        rw [Measure.map_apply h_shear_c.measurable hu]
        have h_le1 : ((volume : Measure Z).prod ν_s) (shearFn ⁻¹' u) =
            ∫⁻ q : Z × ℝ, u.indicator 1 (shearFn q) ∂((volume : Measure Z).prod ν_s) := by
          have h_ind : (shearFn ⁻¹' u).indicator (1 : Z × ℝ → ℝ≥0∞) = fun q => u.indicator 1 (shearFn q) := by
            ext q; by_cases hq : shearFn q ∈ u <;> simp [hq]
          rw [← h_ind, lintegral_indicator_one (hu.preimage h_shear_c.measurable)]
        have h_le2 : (∫⁻ q : Z × ℝ, u.indicator 1 (shearFn q) ∂((volume : Measure Z).prod ν_s)) =
            (ν_s univ) * ∫⁻ z : Z, u.indicator 1 z := by
          rw [lintegral_prod_symm (fun q : Z × ℝ => u.indicator 1 (shearFn q))
            ((measurable_one.indicator hu).comp h_shear_c.measurable).aemeasurable]
          have h_congr (r : ℝ) : (∫⁻ p : Z, u.indicator 1 (p.1 - r, p.2) ∂volume) =
              ∫⁻ z : Z, u.indicator 1 z :=
            (h_shear_mp r).lintegral_comp_emb (e_shear r).measurableEmbedding (u.indicator 1)
          rw [lintegral_congr h_congr, lintegral_const, mul_comm]
        have hu_l : (∫⁻ z : Z, u.indicator 1 z) = 0 := by rw [lintegral_indicator_one hu, hu0]
        exact le_antisymm (h_le1 ▸ h_le2 ▸ by rw [hu_l, mul_zero]) bot_le
      exact measure_mono_null htu h_map_u
    have hD_aem : AEStronglyMeasurable D ((volume : Measure Z).prod ν_s) :=
      (hζδ.1.continuous.comp continuous_snd).aestronglyMeasurable.mul
        ((hF_ext_vol.aestronglyMeasurable.comp_quasiMeasurePreserving h_qmp).sub
          (hF_ext_vol.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).norm
    obtain ⟨M_ζ, hM_ζ⟩ := (isCompact_closedBall (0 : ℝ) δ).bddAbove_image hζδ.1.continuous.norm.continuousOn
    refine ⟨hD_aem, ?_⟩
    change (∫⁻ q : Z × ℝ, ‖D q‖ₑ ∂((volume : Measure Z).prod ν_s)) < ⊤
    rw [lintegral_prod_symm _ hD_aem.eNorm]
    have h_slice_le (s : ℝ) : (∫⁻ p : Z, ‖D (p, s)‖ₑ ∂volume) ≤
        2 * ‖max M_ζ 0‖ₑ * ∫⁻ p : Z, ‖F_ext p‖ₑ ∂volume := by
      by_cases hs : s ∈ Metric.closedBall (0 : ℝ) δ
      · calc
          ∫⁻ p : Z, ‖ζ_δ s * ‖F_ext (p.1 - s, p.2) - F_ext p‖‖ₑ ∂volume
              ≤ ∫⁻ p : Z, ‖max M_ζ 0‖ₑ * (‖F_ext (p.1 - s, p.2)‖ₑ + ‖F_ext p‖ₑ) ∂volume := by
            refine lintegral_mono fun p => ?_
            rw [eNorm_mul]
            have h1 : ‖ζ_δ s‖ₑ ≤ ‖max M_ζ 0‖ₑ := by
              rw [← ofReal_norm, ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (((hM_ζ ⟨s, hs, rfl⟩).trans (le_max_left _ _)).trans (le_abs_self _))
            have h2 : ‖‖F_ext (p.1 - s, p.2) - F_ext p‖‖ₑ ≤ ‖F_ext (p.1 - s, p.2)‖ₑ + ‖F_ext p‖ₑ := by
              rw [← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _), ← ofReal_norm, ← ofReal_norm,
                ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
            exact mul_le_mul' h1 h2
          _ = ‖max M_ζ 0‖ₑ * ((∫⁻ p : Z, ‖F_ext (p.1 - s, p.2)‖ₑ ∂volume) + ∫⁻ p : Z, ‖F_ext p‖ₑ ∂volume) := by
            have h_aem1 : AEMeasurable (fun p : Z => ‖F_ext (p.1 - s, p.2)‖ₑ) volume :=
              (hF_ext_vol.aestronglyMeasurable.comp_quasiMeasurePreserving (h_shear_mp s).quasiMeasurePreserving).eNorm
            have h_aem2 : AEMeasurable (fun p : Z => ‖F_ext p‖ₑ) volume := hF_ext_vol.aestronglyMeasurable.eNorm
            have h_aem_sum : AEMeasurable (fun p : Z => ‖F_ext (p.1 - s, p.2)‖ₑ + ‖F_ext p‖ₑ) volume :=
              h_aem1.add h_aem2
            rw [lintegral_const_mul'' _ h_aem_sum, lintegral_add_left' h_aem1]
          _ = 2 * ‖max M_ζ 0‖ₑ * ∫⁻ p : Z, ‖F_ext p‖ₑ ∂volume := by
            have h_eq := (h_shear_mp s).lintegral_comp_emb (e_shear s).measurableEmbedding (fun z => ‖F_ext z‖ₑ)
            rw [h_eq, ← two_mul]; ring
      · have hs0 : ζ_δ s = 0 := hζ_out s (by simpa [Metric.mem_closedBall, Real.dist_eq] using hs)
        dsimp only [D]
        simp only [hs0, zero_mul, eNorm_zero, lintegral_zero, zero_le]
    refine lt_of_le_of_lt (lintegral_mono h_slice_le) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) eNorm_lt_top) hF_ext_vol.2)
      (measure_lt_top ν_s _)
  have h_pt_diff : ∀ᵐ p : Z ∂volume,
      ‖(if p.1 ∈ Ioo 0 T then F_δ p - F_ε p else 0)‖ ≤ ∫ s in Metric.closedBall (0 : ℝ) δ, D (p, s) := by
    filter_upwards [hF_ext_slice] with p hp_sl
    by_cases hp : p.1 ∈ Ioo 0 T
    · simp only [hp, ite_true]
      have h_eq1 : F_δ p = ∫ s in Metric.closedBall (0 : ℝ) δ, ζ_δ s • F_ext (p.1 - s, p.2) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
          rw [hζ_out s (by simpa [Metric.mem_closedBall, Real.dist_eq] using hs), zero_smul]]
        refine (?_ : (∫ s : ℝ, ζ_δ s • F_ext (p.1 - s, p.2)) = F_δ p).symm
        calc
          ∫ s : ℝ, ζ_δ s • F_ext (p.1 - s, p.2) =
              ∫ τ : ℝ, ζ_δ (p.1 - τ) • F_ext (τ, p.2) := by
            simpa only [sub_sub_cancel] using
              integral_sub_left_eq_self (fun τ => ζ_δ (p.1 - τ) • F_ext (τ, p.2)) volume p.1
          _ = ∫ τ in Ioo 0 T, ζ_δ (p.1 - τ) • F_ext (τ, p.2) := by
            refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ => ?_).symm
            simp [F_ext, extendedField, hτ]
          _ = F_δ p := by
            refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun τ hτ => ?_)
            simp [F_ext, extendedField, hτ]
      have h_kmass_ball : (∫ s in Metric.closedBall (0 : ℝ) δ, ζ_δ s) = 1 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs =>
            hζ_out s (by simpa [Metric.mem_closedBall, Real.dist_eq] using hs),
          hζδ.2.2.2.1]
      have h_eq2 : F_ε p = ∫ s in Metric.closedBall (0 : ℝ) δ, ζ_δ s • F_ext p := by
        rw [integral_smul_const, h_kmass_ball, one_smul]
        simp [F_ext, extendedField, hp]
      have hi1 : IntegrableOn (fun s : ℝ => ζ_δ s • F_ext (p.1 - s, p.2)) (Metric.closedBall (0 : ℝ) δ) := by
        obtain ⟨M_ζ, hM_ζ⟩ := (isCompact_closedBall (0 : ℝ) δ).bddAbove_image hζδ.1.continuous.norm.continuousOn
        have h_sh : Integrable (fun s : ℝ => F_ext (p.1 - s, p.2)) volume :=
          (volume.measurePreserving_sub_left p.1 |>.integrable_comp_emb (Homeomorph.subLeft p.1).measurableEmbedding).mpr hp_sl
        refine ((h_sh.norm.const_mul (max M_ζ 0)).mono'
          ((hζδ.1.continuous.aestronglyMeasurable).smul h_sh.aestronglyMeasurable) (Eventually.of_forall fun s => ?_)).integrableOn
        change ‖ζ_δ s • F_ext (p.1 - s, p.2)‖ ≤ max M_ζ 0 * ‖F_ext (p.1 - s, p.2)‖
        rw [norm_smul, Real.norm_eq_abs]
        by_cases hs : s ∈ Metric.closedBall (0 : ℝ) δ
        · exact mul_le_mul ((hM_ζ ⟨s, hs, rfl⟩).trans (le_max_left _ _)) le_rfl (norm_nonneg _) (le_max_right _ _)
        · rw [hζ_out s (by simpa [Metric.mem_closedBall, Real.dist_eq] using hs), abs_zero, zero_mul]
          exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
      have hi2 : IntegrableOn (fun s : ℝ => ζ_δ s • F_ext p) (Metric.closedBall (0 : ℝ) δ) :=
        ((hζδ.1.continuous).smul continuous_const).continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : ℝ) δ)
      rw [h_eq1, h_eq2, ← integral_sub hi1 hi2]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine le_of_eq (setIntegral_congr_ae Metric.isClosed_closedBall.measurableSet
        (Eventually.of_forall fun s _ => ?_))
      change ‖ζ_δ s • F_ext (p.1 - s, p.2) - ζ_δ s • F_ext p‖ = D (p, s)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hζδ.2.2.1 s)]
    · simp only [hp, ite_false, norm_zero]
      exact setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun s _ =>
        mul_nonneg (hζδ.2.2.1 s) (norm_nonneg _)
  have h_int_D_p : Integrable (fun p : Z => ∫ s in Metric.closedBall (0 : ℝ) δ, D (p, s)) volume :=
    hD_int.integral_prod_left
  have h_st_eq : (∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖F_δ p - F_ε p‖) =
      ∫ p : Z, ‖if p.1 ∈ Ioo 0 T then F_δ p - F_ε p else 0‖ :=
    (setIntegral_congr_ae (measurableSet_Ioo.prod MeasurableSet.univ)
      (Eventually.of_forall fun p hp => by simp only [hp.1, ite_true])).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
        have hp' : p.1 ∉ Ioo 0 T := fun h => hp ⟨h, trivial⟩
        simp only [hp', ite_false, norm_zero])
  have h_lhs_i : Integrable (fun p : Z => ‖if p.1 ∈ Ioo 0 T then F_δ p - F_ε p else 0‖) volume := by
    have h_eq_ind : (fun p : Z => if p.1 ∈ Ioo 0 T then F_δ p - F_ε p else 0) =
        (Ioo 0 T ×ˢ (univ : Set P)).indicator (fun p => F_δ p - F_ext p) := by
      ext p
      by_cases hp : p.1 ∈ Ioo 0 T
      · have hmem : p ∈ Ioo 0 T ×ˢ (univ : Set P) := ⟨hp, trivial⟩
        rw [Set.indicator_of_mem hmem]
        simp only [hp, ite_true, F_ext, extendedField]
      · have hmem : p ∉ Ioo 0 T ×ˢ (univ : Set P) := fun h => hp h.1
        rw [Set.indicator_of_notMem hmem]
        simp only [hp, ite_false]
    have h_eq_norm : (fun p : Z => ‖if p.1 ∈ Ioo 0 T then F_δ p - F_ε p else 0‖) =
        fun p : Z => ‖(Ioo 0 T ×ˢ (univ : Set P)).indicator (fun p => F_δ p - F_ext p) p‖ := by
      funext p
      exact congrArg norm (congrFun h_eq_ind p)
    have h_aem_lhs : AEStronglyMeasurable
        (fun p : Z => ‖if p.1 ∈ Ioo 0 T then F_δ p - F_ε p else 0‖) volume := by
      rw [h_eq_norm]
      exact (((hFδ_cont δ hδ_half).aestronglyMeasurable.sub
        hF_ext_vol.aestronglyMeasurable).indicator (measurableSet_Ioo.prod MeasurableSet.univ)).norm
    refine h_int_D_p.mono' h_aem_lhs ?_
    filter_upwards [h_pt_diff] with p hp
    rwa [Real.norm_of_nonneg (norm_nonneg _)]
  calc
    ∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖F_δ p - F_ε p‖
        = ∫ p : Z, ‖if p.1 ∈ Ioo 0 T then F_δ p - F_ε p else 0‖ := h_st_eq
    _ ≤ ∫ p : Z, ∫ s in Metric.closedBall (0 : ℝ) δ, D (p, s) :=
      integral_mono_ae h_lhs_i h_int_D_p h_pt_diff
    _ = ∫ s in Metric.closedBall (0 : ℝ) δ, ∫ p : Z, ζ_δ s * ‖F_ext (p.1 - s, p.2) - F_ext p‖ :=
      integral_integral_swap hD_int
    _ ≤ ∫ s in Metric.closedBall (0 : ℝ) δ, ζ_δ s * (η / 2) := by
      have h_rhs_i : IntegrableOn (fun s : ℝ => ζ_δ s * (η / 2)) (Metric.closedBall (0 : ℝ) δ) :=
        ((hζδ.1.continuous).mul_const _).continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ) δ)
      refine setIntegral_mono_on hD_int.integral_prod_right h_rhs_i
        Metric.isClosed_closedBall.measurableSet fun s hs => ?_
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hζδ.2.2.1 s)
      have hs_dist : dist s 0 < r₀ := by
        rw [Real.dist_eq, sub_zero]
        have hs' : |s| ≤ δ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hs
        exact hs'.trans_lt hδ_lt_r0
      have h_bd := h_r0 hs_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h_bd
      exact h_bd.le
    _ = η / 2 := by
      rw [integral_mul_const]
      have h_km : (∫ s in Metric.closedBall (0 : ℝ) δ, ζ_δ s) = 1 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs =>
            hζ_out s (by simpa [Metric.mem_closedBall, Real.dist_eq] using hs),
          hζδ.2.2.2.1]
      rw [h_km, one_mul]
    _ < η := by linarith

private theorem time_mollify_action_tendsto
    {T R₁ δ₀ : ℝ} (_hT : 0 ≤ T) (_hR₁ : 0 ≤ R₁) (hδ₀ : 0 < δ₀)
    {Φ : ℝ × P → P} (ρ_ε : Z → ℝ) (F_ε : Z → V)
    (hρ_cont : Continuous ρ_ε) (hρ_nn : ∀ p, 0 ≤ ρ_ε p)
    (hρ_supp : ∀ t ∈ Icc 0 T, ∀ z ∉ Metric.closedBall (0 : P) R₁, ρ_ε (t, z) = 0)
    (hF_i : Integrable F_ε (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume))
    (hact_ε : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖F_ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε p)) < ⊤)
    (hρ_ext_cont : Continuous (extendedDensity T Φ ρ_ε))
    (hρ_ext_nn : ∀ p, 0 ≤ extendedDensity T Φ ρ_ε p)
    (hρ_ext_eq : ∀ t ∈ Icc 0 T, ∀ z : P, extendedDensity T Φ ρ_ε (t, z) = ρ_ε (t, z))
    (hFδ_cont : ∀ δ ∈ Ioc 0 (δ₀ / 2),
      Continuous (timeMollifyField (scaledTimeKernel compactRecoveryTimeKernel δ) T F_ε))
    (h_δ_basic : ∀ δ ∈ Ioc 0 (δ₀ / 2),
      let ρ_δ := timeMollifyDensity (scaledTimeKernel compactRecoveryTimeKernel δ) δ₀ T
        (extendedDensity T Φ ρ_ε)
      let F_δ := timeMollifyField (scaledTimeKernel compactRecoveryTimeKernel δ) T F_ε
      (∀ p, 0 ≤ ρ_δ p) ∧
      (∀ p : Z, p.2 ∉ Metric.closedBall (0 : P) (R₁ + 1) → ρ_δ p = 0 ∧ F_δ p = 0) ∧
      Continuous ρ_δ)
    (h_wL1 : Tendsto (fun δ : ℝ => ∫ p in Ioo 0 T ×ˢ (univ : Set P),
      (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) *
        |timeMollifyDensity (scaledTimeKernel compactRecoveryTimeKernel δ) δ₀ T
          (extendedDensity T Φ ρ_ε) p - ρ_ε p|) (𝓝[>] 0) (𝓝 0))
    (h_FL1 : Tendsto (fun δ : ℝ => ∫ p in Ioo 0 T ×ˢ (univ : Set P),
      ‖timeMollifyField (scaledTimeKernel compactRecoveryTimeKernel δ) T F_ε p - F_ε p‖)
      (𝓝[>] 0) (𝓝 0)) :
    let ζ := compactRecoveryTimeKernel
    let ρ_δ := fun δ => timeMollifyDensity (scaledTimeKernel ζ δ) δ₀ T (extendedDensity T Φ ρ_ε)
    let F_δ := fun δ => timeMollifyField (scaledTimeKernel ζ δ) T F_ε
    Tendsto (fun δ : ℝ => ∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖F_δ δ p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_δ δ p))
      (𝓝[>] 0)
      (𝓝 (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F_ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε p))) ∧
    Tendsto (fun δ : ℝ => (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖F_δ δ p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_δ δ p)).toReal)
      (𝓝[>] 0)
      (𝓝 (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F_ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε p)).toReal) := by
  intro ζ ρ_δ F_δ
  let ν_t : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_st : Measure Z := ν_t.prod volume
  have h_st_eq : (volume : Measure Z).restrict (Ioo 0 T ×ˢ (univ : Set P)) = μ_st :=
    (prod_volume_restrict_Ioo 0 T).symm
  have h_int_of_cont_supp : ∀ {E : Type} [NormedAddCommGroup E] (g : Z → E),
      Continuous g →
      (∀ p : Z, p.1 ∈ Ioo 0 T → p.2 ∉ Metric.closedBall (0 : P) (R₁ + 1) → g p = 0) →
      Integrable g μ_st := by
    intro E _ g hg_c hg_s
    let K : Set Z := Icc 0 T ×ˢ Metric.closedBall (0 : P) (R₁ + 1)
    have hK_c : IsCompact K := isCompact_Icc.prod (isCompact_closedBall (0 : P) (R₁ + 1))
    obtain ⟨M, hM⟩ := hK_c.bddAbove_image hg_c.norm.continuousOn
    refine ((integrableOn_const (C := max M 0)
      (measure_prod_Icc_closedBall_lt_top 0 T 0 T (R₁ + 1)).ne).integrable_indicator
      (measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet)).mono'
      hg_c.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
      with p hp
    by_cases hz : p.2 ∈ Metric.closedBall (0 : P) (R₁ + 1)
    · have hpK : p ∈ K := ⟨Ioo_subset_Icc_self hp, hz⟩
      change ‖g p‖ ≤ K.indicator (fun _ => max M 0) p
      rw [Set.indicator_of_mem hpK]
      exact (hM ⟨p, hpK, rfl⟩).trans (le_max_left _ _)
    · rw [hg_s p hp hz, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) p
  have h_rew_qa (r : Z → ℝ) (hrn : ∀ p, 0 ≤ r p) (B : Z → V) (p : Z) :
      (‖B p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (r p) = quadraticAction (r p).toNNReal (B p) := by
    unfold quadraticAction
    conv_lhs => rw [← Real.coe_toNNReal (r p) (hrn p), ENNReal.ofReal_coe_nnreal]
  have h_tendsto_enn : Tendsto (fun δ : ℝ => ∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖F_δ δ p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_δ δ p))
      (𝓝[>] 0)
      (𝓝 (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F_ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε p))) := by
    rw [Filter.tendsto_iff_seq_tendsto]
    intro δ_seq hδ_seq
    have h_ev : ∀ᶠ n in atTop, δ_seq n ∈ Ioc 0 (δ₀ / 2) :=
      hδ_seq (Ioc_mem_nhdsGT (by positivity))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h_ev
    let y : ℕ → ℝ := fun n => δ_seq (n + N)
    have hy_mem (n : ℕ) : y n ∈ Ioc 0 (δ₀ / 2) := hN (n + N) (Nat.le_add_left N n)
    have hr (n : ℕ) : Integrable (ρ_δ (y n)) μ_st :=
      h_int_of_cont_supp (ρ_δ (y n)) (h_δ_basic (y n) (hy_mem n)).2.2
        fun p _ hp => ((h_δ_basic (y n) (hy_mem n)).2.1 p hp).1
    have hs : Integrable ρ_ε μ_st :=
      h_int_of_cont_supp ρ_ε hρ_cont fun p hp1 hp2 =>
        hρ_supp p.1 (Ioo_subset_Icc_self hp1) p.2 fun hmem =>
          hp2 (Metric.closedBall_subset_closedBall (by linarith) hmem)
    have hB (n : ℕ) : Integrable (F_δ (y n)) μ_st :=
      h_int_of_cont_supp (F_δ (y n)) (hFδ_cont (y n) (hy_mem n))
        fun p _ hp => ((h_δ_basic (y n) (hy_mem n)).2.1 p hp).2
    have h_wL1_y : Tendsto (fun n => ∫ p : Z,
        (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ (y n) p - ρ_ε p| ∂μ_st) atTop (𝓝 0) := by
      have hc := h_wL1.comp (hδ_seq.comp (tendsto_add_atTop_nat N))
      simpa only [Function.comp_def, h_st_eq] using hc
    have h_FL1_y : Tendsto (fun n => ∫ p : Z, ‖F_δ (y n) p - F_ε p‖ ∂μ_st) atTop (𝓝 0) := by
      have hc := h_FL1.comp (hδ_seq.comp (tendsto_add_atTop_nat N))
      simpa only [Function.comp_def, h_st_eq] using hc
    have hrconv : Tendsto (fun n => (hr n).toL1 (ρ_δ (y n))) atTop (𝓝 (hs.toL1 ρ_ε)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h_wL1_y
      rw [← Integrable.toL1_sub _ _ _ hs, L1.norm_of_fun_eq_integral_norm]
      refine integral_mono_ae ((hr n).sub hs).norm ?_ ?_
      · let K : Set Z := Icc 0 T ×ˢ Metric.closedBall (0 : P) (R₁ + 1)
        have hK_c : IsCompact K := isCompact_Icc.prod (isCompact_closedBall (0 : P) (R₁ + 1))
        have h_cont : Continuous (fun p : Z => (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ (y n) p - ρ_ε p|) :=
          ((continuous_const.add (continuous_snd.fst.norm.pow 2)).add
            (continuous_snd.snd.norm.pow 2)).mul ((h_δ_basic (y n) (hy_mem n)).2.2.sub hρ_cont).abs
        obtain ⟨M, hM⟩ := hK_c.bddAbove_image h_cont.norm.continuousOn
        refine ((integrableOn_const (C := max M 0)
          (measure_prod_Icc_closedBall_lt_top 0 T 0 T (R₁ + 1)).ne).integrable_indicator
          (measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet)).mono'
          h_cont.aestronglyMeasurable ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
          with p hp
        by_cases hz : p.2 ∈ Metric.closedBall (0 : P) (R₁ + 1)
        · have hpK : p ∈ K := ⟨Ioo_subset_Icc_self hp, hz⟩
          change ‖(1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ (y n) p - ρ_ε p|‖ ≤ K.indicator (fun _ => max M 0) p
          rw [Set.indicator_of_mem hpK]
          exact (hM ⟨p, hpK, rfl⟩).trans (le_max_left _ _)
        · have h1 : ρ_δ (y n) p = 0 := ((h_δ_basic (y n) (hy_mem n)).2.1 p hz).1
          have h2 : ρ_ε p = 0 := hρ_supp p.1 (Ioo_subset_Icc_self hp) p.2 fun hm =>
            hz (Metric.closedBall_subset_closedBall (by linarith) hm)
          simp [h1, h2]
          exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) p
      · filter_upwards with p
        change ‖ρ_δ (y n) p - ρ_ε p‖ ≤ (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ (y n) p - ρ_ε p|
        rw [Real.norm_eq_abs]
        have h1_le : 1 ≤ 1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 := by
          have : 0 ≤ ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 := by positivity
          linarith
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le (abs_nonneg _)
    have hBconv : Tendsto (fun n => (hB n).toL1 (F_δ (y n))) atTop (𝓝 (hF_i.toL1 F_ε)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine h_FL1_y.congr fun n => ?_
      rw [← Integrable.toL1_sub _ _ _ hF_i, L1.norm_of_fun_eq_integral_norm]
      rfl
    have hupper (n : ℕ) : (∫⁻ p : Z, quadraticAction (ρ_δ (y n) p).toNNReal (F_δ (y n) p) ∂μ_st) ≤
        ∫⁻ p : Z, quadraticAction (ρ_ε p).toNNReal (F_ε p) ∂μ_st := by
      have hle := time_mollify_action_le hδ₀ (hy_mem n) ρ_ε F_ε hρ_cont hρ_nn hF_i
        hρ_ext_cont hρ_ext_nn hρ_ext_eq
      simp_rw [h_rew_qa _ (h_δ_basic (y n) (hy_mem n)).1 _, h_rew_qa _ hρ_nn _] at hle
      rwa [← h_st_eq]
    have h_act_y := tendsto_action_of_toL1_and_le hr hs
      (fun n => Eventually.of_forall (h_δ_basic (y n) (hy_mem n)).1)
      (Eventually.of_forall hρ_nn) hB hF_i hrconv hBconv hupper
    have h_eq_y : (fun n => ∫⁻ p : Z, quadraticAction (ρ_δ (y n) p).toNNReal (F_δ (y n) p) ∂μ_st) =
        fun n => ∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F_δ (y n) p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_δ (y n) p) := by
      funext n
      rw [h_st_eq]
      exact lintegral_congr fun p => (h_rew_qa _ (h_δ_basic (y n) (hy_mem n)).1 _ p).symm
    have h_eq_ε : (∫⁻ p : Z, quadraticAction (ρ_ε p).toNNReal (F_ε p) ∂μ_st) =
        ∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F_ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε p) := by
      rw [h_st_eq]
      exact lintegral_congr fun p => (h_rew_qa _ hρ_nn _ p).symm
    rw [h_eq_y, h_eq_ε] at h_act_y
    exact (tendsto_add_atTop_iff_nat N).mp (by simpa only [Function.comp_def, y] using h_act_y)
  exact ⟨h_tendsto_enn, (ENNReal.tendsto_toReal hact_ε.ne).comp h_tendsto_enn⟩

/-- Step 3 of Theorem A.7 (`thm:recovery`): Hamiltonian extension beyond `[0, T]`
followed by time mollification produces jointly `ContDiff ℝ ∞` compactly supported
density-current pairs `(ν_δ, ρ_δ, F_δ)` converging as `δ → 0⁺` uniformly in `W₂`,
total entropy, and `x`-marginal entropy, and in weighted space-time `L¹`, current `L¹`,
and quadratic action. -/
theorem hamiltonian_time_smoothing
    (T : ℝ) (hT : 0 ≤ T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (R R₁ : ℝ) (hR : 0 ≤ R) (hR₁ : 0 ≤ R₁)
    (νR : C(Icc 0 T, ProbabilityMeasure P)) (ρR : Z → ℝ) (FR : Z → V)
    (hρR_m : Measurable ρR) (hFR_m : Measurable FR) (hρR_nn : ∀ p, 0 ≤ ρR p)
    (h_suppR : ∀ p : Z, p.2 ∉ Metric.closedBall (0 : P) R → ρR p = 0 ∧ FR p = 0)
    (hνR_vol : ∀ t : Icc 0 T,
      (νR t : Measure P) (Metric.closedBall (0 : P) R)ᶜ = 0 ∧
      (νR t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρR (t.1, z))))
    (hactR : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p)) < ⊤)
    {k_p : P → ℝ} (hkp : ContDiff ℝ ∞ k_p)
    (ν_ε : C(Icc 0 T, ProbabilityMeasure P)) (ρ_ε : Z → ℝ) (F_ε : Z → V)
    (hρ_cont : Continuous ρ_ε)
    (hρ_sm : ∀ t : ℝ, ContDiff ℝ ∞ (fun z : P => ρ_ε (t, z)))
    (hρ_nn : ∀ p, 0 ≤ ρ_ε p)
    (hρ_mass : ∀ t : ℝ, (∫ z : P, ρ_ε (t, z)) = 1)
    (hν_vol : ∀ t : Icc 0 T,
      (ν_ε t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ_ε (t.1, z))))
    (hF_vac : ∀ p, ρ_ε p = 0 → F_ε p = 0)
    (hρ_supp : ∀ t ∈ Icc 0 T, ∀ z ∉ Metric.closedBall (0 : P) R₁, ρ_ε (t, z) = 0)
    (hF_supp : ∀ p : Z, p.2 ∉ Metric.closedBall (0 : P) R₁ → F_ε p = 0)
    (hρ_conv : ∀ t ∈ Icc 0 T, ∀ z : P, ρ_ε (t, z) =
      ∫ y in Metric.closedBall (0 : P) R,
        k_p (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) * ρR (t, y))
    (hF_conv : ∀ t ∈ Ioo 0 T, ∀ z : P, F_ε (t, z) =
      (∫ y in Metric.closedBall (0 : P) R,
        k_p (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • FR (t, y)) +
        ρ_ε (t, z) • gradient U z.1 -
        (∫ y in Metric.closedBall (0 : P) R,
          k_p (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • (ρR (t, y) • gradient U y.1)))
    (hPDE : HasWeakDivergenceZero ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun p => (ρ_ε p, (ρ_ε p • p.2.2, -(ρ_ε p • gradient U p.2.1) + F_ε p))))
    (hF_i : Integrable F_ε (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume))
    (hact_ε : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖F_ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε p)) < ⊤)
    (hent_ε : ∀ t : Icc 0 T,
      klDiv (ν_ε t : Measure P) ((gibbsMeasure volume U hZ).prod (stdGaussian V)) ≠ ⊤ ∧
      klDiv ((ν_ε t : Measure P).fst) (gibbsMeasure volume U hZ) ≠ ⊤) :
    let μ_X := gibbsMeasure volume U hZ
    let μ := μ_X.prod (stdGaussian V)
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
      ∃ (ν_δ : ∀ δ ∈ Ioc 0 (δ₀ / 2), C(Icc 0 T, ProbabilityMeasure P))
        (ρ_δ : ℝ → Z → ℝ) (F_δ : ℝ → Z → V),
      (∀ (δ : ℝ) (hδ : δ ∈ Ioc 0 (δ₀ / 2)),
        ContDiff ℝ ∞ (ρ_δ δ) ∧
        ContDiff ℝ ∞ (F_δ δ) ∧
        (∀ p, 0 ≤ ρ_δ δ p) ∧
        (∀ p : Z, p.2 ∉ Metric.closedBall (0 : P) (R₁ + 1) → ρ_δ δ p = 0 ∧ F_δ δ p = 0) ∧
        (∀ p, ρ_δ δ p = 0 → F_δ δ p = 0) ∧
        (∀ t ∈ Icc 0 T, (∫ z : P, ρ_δ δ (t, z)) = 1) ∧
        (∀ t : Icc 0 T, (ν_δ δ hδ t : Measure P) =
          volume.withDensity (fun z => ENNReal.ofReal (ρ_δ δ (t.1, z)))) ∧
        (∀ t : Icc 0 T, (ν_δ δ hδ t : Measure P) (Metric.closedBall (0 : P) (R₁ + 1))ᶜ = 0) ∧
        HasWeakDivergenceZero ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
          (fun p => (ρ_δ δ p, (ρ_δ δ p • p.2.2, -(ρ_δ δ p • gradient U p.2.1) + F_δ δ p))) ∧
        (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F_δ δ p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_δ δ p)) ≤
          ∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
            (‖F_ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε p)) ∧
      Tendsto (fun δ : ℝ => ∫ p in Ioo 0 T ×ˢ (univ : Set P),
        (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_δ δ p - ρ_ε p|) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ : ℝ => ∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖F_δ δ p - F_ε p‖)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ : ℝ => ∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F_δ δ p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_δ δ p))
        (𝓝[>] 0)
        (𝓝 (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F_ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε p))) ∧
      Tendsto (fun δ : ℝ => (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F_δ δ p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_δ δ p)).toReal)
        (𝓝[>] 0)
        (𝓝 (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F_ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε p)).toReal) ∧
      (∀ η > 0, ∃ δ₁, ∃ (hδ₁ : δ₁ ∈ Ioo 0 (δ₀ / 2)), ∀ (δ : ℝ) (hδ : δ ∈ Ioc 0 δ₁),
        let hδ_full : δ ∈ Ioc 0 (δ₀ / 2) := ⟨hδ.1, hδ.2.trans hδ₁.2.le⟩
        ∀ t : Icc 0 T,
          wasserstein 2 ((ν_δ δ hδ_full t).map (WithLp.toLp 2))
            ((ν_ε t).map (WithLp.toLp 2)) ≤ ENNReal.ofReal η ∧
          klDiv (ν_δ δ hδ_full t : Measure P) μ ≠ ⊤ ∧
          |(klDiv (ν_δ δ hδ_full t : Measure P) μ).toReal -
            (klDiv (ν_ε t : Measure P) μ).toReal| ≤ η ∧
          klDiv ((ν_δ δ hδ_full t : Measure P).fst) μ_X ≠ ⊤ ∧
          |(klDiv ((ν_δ δ hδ_full t : Measure P).fst) μ_X).toReal -
            (klDiv ((ν_ε t : Measure P).fst) μ_X).toReal| ≤ η) := by
  classical
  intro μ_X μ
  obtain ⟨δ₀, Φ, hδ₀, hδ₀_half, hA_sm, _hA_supp, hΦ_sm, hΦ_zero, hΦ_ode, hΦ_grp, hA_eq,
      _hΦ_in, hΦ_out⟩ :=
    truncated_hamiltonian_flow_confinement U hU R₁ hR₁
  let ν_t : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_st : Measure Z := ν_t.prod volume
  have h_st_eq : (volume : Measure Z).restrict (Ioo 0 T ×ˢ (univ : Set P)) = μ_st :=
    (prod_volume_restrict_Ioo 0 T).symm
  have hρR_i : Integrable ρR μ_st := by
    have hocc_wd : occupationMeasure hT νR = μ_st.withDensity (fun p => ENNReal.ofReal (ρR p)) :=
      occupationMeasure_eq_withDensity_prod_of_aemeasurable hT νR volume hρR_m.aemeasurable
        fun t => (hνR_vol t).2
    refine integrable_of_lintegral_ofReal_lt_top hρR_m.aestronglyMeasurable
      (Eventually.of_forall hρR_nn) ?_
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hocc_wd]
    exact measure_lt_top _ _
  have hact_st : (∫⁻ p, (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p) ∂μ_st) < ⊤ := by
    rwa [← h_st_eq]
  have hFR_i : Integrable FR μ_st :=
    integrable_field_of_real_action hρR_i (Eventually.of_forall hρR_nn)
      hFR_m.aestronglyMeasurable hact_st.ne
  have hρ_conv_kern : ∀ t ∈ Ioo 0 T, ∀ z : P, ρ_ε (t, z) =
      ∫ y, k_p (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) ∂(probabilityCurveKernel hT νR t) := by
    intro t ht z
    have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    change ρ_ε (t, z) = ∫ y, k_p (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2)
      ∂(νR (projIcc 0 T hT t) : Measure P)
    have hm_ρR_t : Measurable (fun z : P => ρR (t, z)) :=
      hρR_m.comp (measurable_const.prodMk measurable_id)
    rw [projIcc_of_mem hT ht_icc, (hνR_vol ⟨t, ht_icc⟩).2]
    dsimp only
    rw [integral_withDensity_eq_integral_toReal_smul₀ hm_ρR_t.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      hρ_conv t ht_icc z]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).trans
      (integral_congr_ae (Eventually.of_forall fun y => ?_))
    · rw [(h_suppR (t, y) hy).1, mul_zero]
    · simp only [ENNReal.toReal_ofReal (hρR_nn (t, y)), smul_eq_mul, mul_comm]
  have h_ext := extended_weak_pde hT hδ₀ hU _ hA_sm
    (fun x hx => hA_eq x (Metric.closedBall_subset_closedBall (by linarith) hx))
    hΦ_sm hΦ_zero hΦ_ode hΦ_grp
    hΦ_out ν_ε ρ_ε F_ε hρ_cont hρ_sm hρ_nn hρ_mass hρ_supp hν_vol hF_vac hPDE hF_i
  obtain ⟨hρ_ext_cont, hρ_ext_nn, hρ_ext_supp, hρ_ext_mass, hJ_ext_i, hPDE_ext⟩ := h_ext
  have h_ext_eq (t : ℝ) (_ : t ∈ Icc 0 T) (z : P) : extendedDensity T Φ ρ_ε (t, z) = ρ_ε (t, z) := by
    rename_i ht
    simp [extendedDensity, not_lt.mpr ht.1, ht.2]
  have hζ := compactRecoveryTimeKernel_props
  let ρ_δ : ℝ → Z → ℝ := fun δ =>
    timeMollifyDensity (scaledTimeKernel compactRecoveryTimeKernel δ) δ₀ T (extendedDensity T Φ ρ_ε)
  let F_δ : ℝ → Z → V := fun δ =>
    timeMollifyField (scaledTimeKernel compactRecoveryTimeKernel δ) T F_ε
  have h_sm (δ : ℝ) (hδ : δ ∈ Ioc 0 (δ₀ / 2)) :
      ContDiff ℝ ∞ (ρ_δ δ) ∧ ContDiff ℝ ∞ (F_δ δ) := by
    have hζδ := scaledTimeKernel_props hζ.1 hζ.2.1 hζ.2.2.1 hζ.2.2.2.1 hζ.2.2.2.2.1
      hζ.2.2.2.2.2 hδ.1
    exact time_mollify_smoothness hT hR hδ₀ hU hζδ.1 hkp hΦ_sm νR ρR FR
      (fun t => (hνR_vol t).1) hρR_i hFR_i h_suppR ρ_ε F_ε hρ_cont hρ_sm hρ_conv hF_conv
      hρ_conv_kern hρ_ext_cont
  have h_basic (δ : ℝ) (hδ : δ ∈ Ioc 0 (δ₀ / 2)) :=
    time_mollify_basic_and_pde hT hR₁ hδ₀ hδ hU ν_ε ρ_ε F_ε hρ_cont hρ_nn hF_vac hF_supp
      hF_i hρ_ext_cont hρ_ext_nn hρ_ext_supp hρ_ext_mass hJ_ext_i hPDE_ext (h_sm δ hδ).1
  let ν_δ : ∀ δ ∈ Ioc 0 (δ₀ / 2), C(Icc 0 T, ProbabilityMeasure P) := fun δ hδ =>
    Classical.choose (h_basic δ hδ).2.2.2.2.1
  have hν_δ_spec (δ : ℝ) (hδ : δ ∈ Ioc 0 (δ₀ / 2)) :
      (∀ t : Icc 0 T, (ν_δ δ hδ t : Measure P) =
        volume.withDensity (fun z => ENNReal.ofReal (ρ_δ δ (t.1, z)))) ∧
      (∀ t : Icc 0 T, (ν_δ δ hδ t : Measure P) (Metric.closedBall (0 : P) (R₁ + 1))ᶜ = 0) :=
    Classical.choose_spec (h_basic δ hδ).2.2.2.2.1
  have h_dens_lim := time_mollify_uniform_density_limits hT hR₁ hδ₀ U hU hZ ν_ε ρ_ε
    hρ_cont hρ_nn hρ_supp hν_vol hent_ε hρ_ext_cont hρ_ext_supp h_ext_eq ν_δ
    (fun δ hδ => ⟨(h_basic δ hδ).1, fun p hp => ((h_basic δ hδ).2.1 p hp).1,
      (h_basic δ hδ).2.2.2.1, (h_sm δ hδ).1.continuous, (hν_δ_spec δ hδ).1, (hν_δ_spec δ hδ).2⟩)
  have h_FL1 := time_mollify_field_L1_tendsto hδ₀ F_ε hF_i fun δ hδ => (h_sm δ hδ).2.continuous
  have h_act_lim := time_mollify_action_tendsto hT hR₁ hδ₀ ρ_ε F_ε hρ_cont hρ_nn hρ_supp hF_i
    hact_ε hρ_ext_cont hρ_ext_nn h_ext_eq (fun δ hδ => (h_sm δ hδ).2.continuous)
    (fun δ hδ => ⟨(h_basic δ hδ).1, (h_basic δ hδ).2.1, (h_sm δ hδ).1.continuous⟩)
    h_dens_lim.1 h_FL1
  refine ⟨δ₀, hδ₀, hδ₀_half, ν_δ, ρ_δ, F_δ, ?_, h_dens_lim.1, h_FL1, h_act_lim.1,
    h_act_lim.2, h_dens_lim.2⟩
  intro δ hδ
  refine ⟨(h_sm δ hδ).1, (h_sm δ hδ).2, (h_basic δ hδ).1, (h_basic δ hδ).2.1,
    (h_basic δ hδ).2.2.1, (h_basic δ hδ).2.2.2.1, (hν_δ_spec δ hδ).1, (hν_δ_spec δ hδ).2,
    (h_basic δ hδ).2.2.2.2.2, ?_⟩
  exact time_mollify_action_le hδ₀ hδ ρ_ε F_ε hρ_cont hρ_nn hF_i hρ_ext_cont hρ_ext_nn h_ext_eq

end TimeMollification

end SpaceTimeHWI.Kinetic

end
