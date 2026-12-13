/-
Galilean compact-in-phase smoothing for bounded controlled curves (Theorem A.7 Step 2).
-/
module

public import SpaceTimeHWI.Analysis.GalileanApproximation
public import SpaceTimeHWI.Analysis.GalileanCurrentL1
public import SpaceTimeHWI.Kinetic.GalileanContinuity
public import SpaceTimeHWI.Kinetic.GalileanMovingTest
public import SpaceTimeHWI.Kinetic.OccupationDensityAE
public import SpaceTimeHWI.Probability.EntropyConvergence
public import SpaceTimeHWI.Probability.GalileanGibbsPairing
public import SpaceTimeHWI.Probability.Marginal
public import SpaceTimeHWI.Probability.WeakGibbsScore
public import SpaceTimeHWI.Transport.TotalVariationWasserstein
import SpaceTimeHWI.Analysis.WeightedActionSmoothing
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Galilean smoothing of compactly supported controlled curves

Step 2 of Theorem A.7 (`thm:recovery` in `arXiv:2611.04831v2`, lines 1832–1850):
for fixed spatial-velocity cutoff radius `R`, applying the scaled Galilean
phase-space convolution `k_ε` with a smooth, even, compactly supported
unit-mass kernel `θ` to the restricted curve `(ρ_R, F_R)` yields `(ρ_{R,ε}, F_{R,ε})`
with:
1. Joint continuity in `(t, z)`, `ContDiff ℝ ∞` phase regularity at every time,
   uniform compact support in `Metric.closedBall (0 : P) (R + T + 1)` on `[0, T]`,
   vacuum compatibility, weak continuity equation, and explicit convolution formula;
2. Uniform-in-time `W₂` bound `O(ε)`;
3. Weighted space-time `L¹` density convergence as `ε → 0⁺`;
4. Space-time `L¹` current convergence as `ε → 0⁺`;
5. Quadratic action convergence as `ε → 0⁺`;
6. Uniform-in-time total and spatial marginal entropy bounds
   `Ent(ν_{R,ε,t} | μ) ≤ Ent(ν_{R,t} | μ) + C_R ε²` and
   `Ent((ν_{R,ε,t})_X | μ_X) ≤ Ent((ν_{R,t})_X | μ_X) + C_R ε²`.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace Topology
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Transport
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open scoped ENNReal ContDiff Distributions Topology Convolution RealInnerProductSpace

namespace SpaceTimeHWI.Kinetic

local instance compactSmoothingPhaseVolume_isAddHaarMeasure {d : ℕ} :
    (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

local instance compactSmoothingPhaseVolume_isNegInvariant {d : ℕ} :
    (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).IsNegInvariant where
  neg_eq_self := by
    change Measure.map (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => (-z.1, -z.2)) volume = volume
    simpa [Measure.volume_eq_prod, Prod.map_def] using
      (((volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_neg).prod
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_neg)).map_eq

local instance compactSmoothingSpaceVolume_isNegInvariant {d : ℕ} :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).IsNegInvariant where
  neg_eq_self := (volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_neg.map_eq

section GalileanKernel

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Phase" => WithLp 2 (V × V)
local notation "Z" => ℝ × P

/-- Smooth, even, compactly supported unit-mass kernel on `V × V` constructed
from product normalized `ContDiffBump` functions. -/
@[expose] noncomputable def compactRecoveryPhaseKernel (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨1 / 2, 1, by norm_num, by norm_num⟩
  fun z =>
    ((b.normed volume z.1 + b.normed volume (-z.1)) / 2) *
      ((b.normed volume z.2 + b.normed volume (-z.2)) / 2)

theorem compactRecoveryPhaseKernel_props (d : ℕ) :
    let θ := compactRecoveryPhaseKernel d
    ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ (∀ z, 0 ≤ θ z) ∧
      (∫ z, θ z) = 1 ∧ (∀ z, θ (-z) = θ z) ∧
      (∀ z ∈ Function.support θ, ‖z‖ ≤ 1) ∧
      (∫ z, θ z • z) = 0 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    (b.normed volume x + b.normed volume (-x)) / 2
  let θ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    compactRecoveryPhaseKernel d
  have hb_sm : ContDiff ℝ ∞ (b.normed volume) := b.contDiff_normed
  have hb_supp : HasCompactSupport (b.normed volume) := b.hasCompactSupport_normed
  have hb_nn : ∀ x, 0 ≤ b.normed volume x := b.nonneg_normed
  have hb_int : Integrable (b.normed volume) volume := b.integrable_normed
  have hb_mass : (∫ x, b.normed volume x) = 1 := b.integral_normed
  have hu_sm : ContDiff ℝ ∞ u :=
    ((hb_sm.add (hb_sm.comp contDiff_neg)).div_const 2)
  have hu_supp : HasCompactSupport u := by
    have hneg : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) => b.normed volume (-x)) :=
      hb_supp.comp_isClosedEmbedding (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).isClosedEmbedding
    exact HasCompactSupport.of_support_subset_isCompact (hb_supp.add hneg).isCompact fun x hx =>
      subset_tsupport _ fun h0 => hx (by simp only [u, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]; exact h0)
  have hu_nn (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ u x :=
    div_nonneg (add_nonneg (hb_nn x) (hb_nn (-x))) (by norm_num)
  have hu_mass : (∫ x, u x) = 1 := by
    have hneg_int : (∫ x, b.normed volume (-x)) = 1 := by
      simpa only [integral_neg_eq_self] using hb_mass
    rw [integral_div, integral_add hb_int (hb_int.comp_neg), hb_mass, hneg_int]
    norm_num
  have hu_bnd : ∀ x ∈ Function.support u, ‖x‖ ≤ 1 := by
    intro x hx
    have hx' : b.normed volume x ≠ 0 ∨ b.normed volume (-x) ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (by simp [u, h.1, h.2])
    rcases hx' with h1 | h2
    · have hm : x ∈ tsupport (b.normed volume) := subset_tsupport _ h1
      rw [b.tsupport_normed_eq] at hm
      simpa [b] using hm
    · have hm : -x ∈ tsupport (b.normed volume) := subset_tsupport _ h2
      rw [b.tsupport_normed_eq] at hm
      simpa [b] using hm
  have hθ_sm : ContDiff ℝ ∞ θ :=
    (hu_sm.comp contDiff_fst).mul (hu_sm.comp contDiff_snd)
  have hθ_supp : HasCompactSupport θ :=
    HasCompactSupport.of_support_subset_isCompact
      (hu_supp.isCompact.prod hu_supp.isCompact) fun z hz => by
      have hz' : u z.1 * u z.2 ≠ 0 := hz
      have hz1 : u z.1 ≠ 0 := fun h0 => hz' (by rw [h0, zero_mul])
      have hz2 : u z.2 ≠ 0 := fun h0 => hz' (by rw [h0, mul_zero])
      exact ⟨subset_tsupport _ hz1, subset_tsupport _ hz2⟩
  have hθ_nn (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : 0 ≤ θ z :=
    mul_nonneg (hu_nn z.1) (hu_nn z.2)
  have hθ_mass : (∫ z, θ z) = 1 := by
    rw [Measure.volume_eq_prod]
    change (∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), u z.1 * u z.2 ∂(volume.prod volume)) = 1
    rw [integral_prod_mul, hu_mass, mul_one]
  have hθ_even (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : θ (-z) = θ z := by
    dsimp [θ, compactRecoveryPhaseKernel]
    simp only [neg_neg]
    ring_nf
  have hθ_bnd : ∀ z ∈ Function.support θ, ‖z‖ ≤ 1 := by
    intro z hz
    have hz' : u z.1 * u z.2 ≠ 0 := hz
    have hz1 : z.1 ∈ Function.support u := fun h0 => hz' (by rw [h0, zero_mul])
    have hz2 : z.2 ∈ Function.support u := fun h0 => hz' (by rw [h0, mul_zero])
    rw [Prod.norm_def]
    exact max_le (hu_bnd z.1 hz1) (hu_bnd z.2 hz2)
  have hθ_cent : (∫ z, θ z • z) = 0 := by
    have heq : (∫ z, θ z • z) = ∫ z, θ (-z) • (-z) :=
      (integral_neg_eq_self (fun z => θ z • z) volume).symm
    have hneg : (∫ z, θ (-z) • (-z)) = -(∫ z, θ z • z) := by
      simp_rw [hθ_even, smul_neg, integral_neg]
    have hsum : (2 : ℝ) • (∫ z, θ z • z) = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [heq, hneg]
      simp
    exact smul_eq_zero.mp hsum |>.resolve_left (by norm_num)
  exact ⟨hθ_sm, hθ_supp, hθ_nn, hθ_mass, hθ_even, hθ_bnd, hθ_cent⟩

theorem scaledGalileanKernel_props {θ : P → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (_hc : HasCompactSupport θ) (hθ0 : ∀ z, 0 ≤ θ z)
    (hmass : ∫ z, θ z = 1) (hθeven : ∀ z, θ (-z) = θ z)
    (hθsupp : ∀ z ∈ Function.support θ, ‖z‖ ≤ 1)
    {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let k : P → ℝ := fun y => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)
    let kX : V → ℝ := fun x => ∫ v, k (x, v)
    ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧ (∀ y, 0 ≤ k y) ∧ (∫ y, k y) = 1 ∧
      (∀ y, k (-y) = k y) ∧ (∫ y, k y • y) = 0 ∧
      (∀ y ∈ Function.support k,
        ‖y.2‖ ≤ ε ∧ ‖y.1‖ ≤ (1 + T) * ε ∧ ‖y‖ ≤ (1 + T) * ε ∧
          ‖WithLp.toLp 2 y‖ ≤ Real.sqrt ((1 + T) ^ 2 + 1) * ε) ∧
      Continuous kX ∧ HasCompactSupport kX ∧ (∀ x, 0 ≤ kX x) ∧ (∫ x, kX x) = 1 ∧
      (∀ x, kX (-x) = kX x) ∧ (∫ x, kX x • x) = 0 ∧
      (∀ x ∈ Function.support kX, ‖x‖ ≤ (1 + T) * ε) := by
  let k : P → ℝ := fun y => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)
  let kX : V → ℝ := fun x => ∫ v, k (x, v)
  have hsheared : ContDiff ℝ ∞ (scaledPhaseKernel θ ε) := by
    change ContDiff ℝ ∞ (fun z : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • z))
    exact contDiff_const.mul (hθ.comp ((contDiff_const (c := ε⁻¹)).smul contDiff_id))
  have hk_sm : ContDiff ℝ ∞ k :=
    hsheared.comp ((contDiff_fst.sub ((contDiff_const (c := t)).smul contDiff_snd)).prodMk contDiff_snd)
  have hsc_supp : HasCompactSupport (scaledPhaseKernel θ ε) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : P) 1) fun z hz => by
      have hz' := support_scaledPhaseKernel_subset hε.ne' hz
      rcases hz' with ⟨w, hw, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le]
      calc
        ε * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hε1 (norm_nonneg w)
        _ = ‖w‖ := one_mul _
        _ ≤ 1 := hθsupp w hw
  have hk_supp : HasCompactSupport k := by
    change HasCompactSupport (scaledPhaseKernel θ ε ∘ ⇑(galileanShear t).symm)
    exact hsc_supp.comp_homeomorph (galileanShear t).symm
  have hk_nn (y : P) : 0 ≤ k y := scaledPhaseKernel_nonneg hθ0 hε _
  have hk_mass : (∫ y, k y) = 1 := by
    have heq : k = fun y => scaledPhaseKernel θ ε ((galileanShear (-t)) y) := by
      ext y; simp [k, galileanShear, neg_smul, sub_eq_add_neg]
    rw [heq]
    change (∫ y : P, scaledPhaseKernel θ ε ((galileanShear (-t)) y)) = 1
    have hmp := (measurePreserving_galileanShear (d := d) (-t)).integral_comp
      (galileanShear (-t)).toMeasurableEquiv.measurableEmbedding (scaledPhaseKernel θ ε)
    exact hmp.trans (integral_scaledPhaseKernel hmass hε)
  have hk_even (y : P) : k (-y) = k y := by
    dsimp only [k, scaledPhaseKernel]
    rw [Prod.fst_neg, Prod.snd_neg, smul_neg,
      show -(y.1) - -(t • y.2) = -(y.1 - t • y.2) from by abel,
      show (-(y.1 - t • y.2), -y.2) = -(y.1 - t • y.2, y.2) from rfl,
      smul_neg, hθeven]
  have hk_cent : (∫ y, k y • y) = 0 := by
    have heq : (∫ y, k y • y) = ∫ y, k (-y) • (-y) :=
      (integral_neg_eq_self (fun y => k y • y) volume).symm
    have hneg : (∫ y, k (-y) • (-y)) = -(∫ y, k y • y) := by
      simp_rw [hk_even, smul_neg, integral_neg]
    have hsum : (2 : ℝ) • (∫ y, k y • y) = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [heq, hneg]
      simp
    exact smul_eq_zero.mp hsum |>.resolve_left (by norm_num)
  have hk_bnd : ∀ y ∈ Function.support k,
      ‖y.2‖ ≤ ε ∧ ‖y.1‖ ≤ (1 + T) * ε ∧ ‖y‖ ≤ (1 + T) * ε ∧
        ‖WithLp.toLp 2 y‖ ≤ Real.sqrt ((1 + T) ^ 2 + 1) * ε := by
    intro y hy
    have hs := support_scaledPhaseKernel_subset hε.ne' hy
    rcases hs with ⟨w, hw, hw_eq⟩
    have hwb := hθsupp w hw
    rw [Prod.norm_def] at hwb
    have hw1 : ‖w.1‖ ≤ 1 := (le_max_left _ _).trans hwb
    have hw2 : ‖w.2‖ ≤ 1 := (le_max_right _ _).trans hwb
    have h1 : y.1 - t • y.2 = ε • w.1 := congrArg Prod.fst hw_eq.symm
    have h2 : y.2 = ε • w.2 := congrArg Prod.snd hw_eq.symm
    have hy2 : ‖y.2‖ ≤ ε := by
      rw [h2, norm_smul, Real.norm_of_nonneg hε.le]
      exact mul_le_of_le_one_right hε.le hw2
    have hy1 : ‖y.1‖ ≤ (1 + T) * ε := by
      have heq : y.1 = (y.1 - t • y.2) + t • y.2 := by abel
      calc
        ‖y.1‖ ≤ ‖y.1 - t • y.2‖ + ‖t • y.2‖ := by
          conv_lhs => rw [heq]
          exact norm_add_le _ _
        _ = ‖ε • w.1‖ + |t| * ‖y.2‖ := by
          rw [h1, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ε * 1 + T * ε := by
          rw [norm_smul, Real.norm_of_nonneg hε.le, abs_of_nonneg ht.1]
          exact add_le_add (mul_le_mul_of_nonneg_left hw1 hε.le)
            (mul_le_mul ht.2 hy2 (norm_nonneg _) hT)
        _ = (1 + T) * ε := by ring
    have hy_norm : ‖y‖ ≤ (1 + T) * ε := by
      rw [Prod.norm_def]
      exact max_le hy1 (hy2.trans (le_mul_of_one_le_left hε.le (by linarith)))
    have hy_lp : ‖WithLp.toLp 2 y‖ ≤ Real.sqrt ((1 + T) ^ 2 + 1) * ε := by
      have hsq : ‖WithLp.toLp 2 y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
      have hle_sq : ‖WithLp.toLp 2 y‖ ^ 2 ≤ (Real.sqrt ((1 + T) ^ 2 + 1) * ε) ^ 2 := by
        rw [hsq, mul_pow, Real.sq_sqrt (by positivity)]
        have h1sq : ‖y.1‖ ^ 2 ≤ ((1 + T) * ε) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hy1 2
        have h2sq : ‖y.2‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy2 2
        nlinarith
      exact (abs_le_of_sq_le_sq' hle_sq (by positivity)).2
    exact ⟨hy2, hy1, hy_norm, hy_lp⟩
  have hk_zero_v (x v : V) (hv : ε < ‖v‖) : k (x, v) = 0 := by
    by_contra hnz
    exact hv.not_ge (hk_bnd (x, v) hnz).1
  have hk_zero_x (x v : V) (hx : (1 + T) * ε < ‖x‖) : k (x, v) = 0 := by
    by_contra hnz
    exact hx.not_ge (hk_bnd (x, v) hnz).2.1
  have hkX_cont : Continuous kX := by
    have h_eq (x : V) : kX x = ∫ v in Metric.closedBall (0 : V) 1, k (x, v) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
      exact hk_zero_v x v (hε1.trans_lt hv)
    change Continuous (fun x => kX x)
    simp_rw [h_eq]
    obtain ⟨Mk, hMk⟩ := hk_supp.isCompact.bddAbove_image hk_sm.continuous.norm.continuousOn
    let μB : Measure V := volume.restrict (Metric.closedBall (0 : V) 1)
    have hμB_fin : IsFiniteMeasure μB :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall 0 1).measure_lt_top⟩
    refine continuous_of_dominated (μ := μB) (F := fun x v => k (x, v))
      (bound := fun _ => max Mk 0)
      (fun x => (hk_sm.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun x => Eventually.of_forall fun v => ?_) (integrable_const _)
      (Eventually.of_forall fun v => hk_sm.continuous.comp (continuous_id.prodMk continuous_const))
    by_cases hm : (x, v) ∈ tsupport k
    · exact (hMk (mem_image_of_mem _ hm)).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hm, norm_zero]
      exact le_max_right _ _
  have hkX_bnd : ∀ x ∈ Function.support kX, ‖x‖ ≤ (1 + T) * ε := by
    intro x hx
    by_contra hgt
    rw [not_le] at hgt
    exact hx (by dsimp [kX]; simp_rw [hk_zero_x x _ hgt, integral_zero])
  have hkX_supp : HasCompactSupport kX :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : V) ((1 + T) * ε)) fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hkX_bnd x hx
  have hkX_nn (x : V) : 0 ≤ kX x := integral_nonneg fun v => hk_nn (x, v)
  have hkX_mass : (∫ x, kX x) = 1 := by
    have hk_int : Integrable k (volume.prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hk_sm.continuous.integrable_of_hasCompactSupport hk_supp
    calc
      (∫ x, kX x) = ∫ z, k z := (integral_prod k hk_int).symm
      _ = 1 := by
        change (∫ z : P, k z ∂(volume.prod volume)) = 1
        rw [← Measure.volume_eq_prod]; exact hk_mass
  have hkX_even (x : V) : kX (-x) = kX x := by
    dsimp [kX]
    have h1 : (∫ v, k (-x, v)) = ∫ v, k (-x, -v) :=
      (integral_neg_eq_self (fun v => k (-x, v)) volume).symm
    rw [h1]
    exact integral_congr_ae (Eventually.of_forall fun v => hk_even (x, v))
  have hkX_cent : (∫ x, kX x • x) = 0 := by
    have heq : (∫ x, kX x • x) = ∫ x, kX (-x) • (-x) :=
      (integral_neg_eq_self (fun x => kX x • x) volume).symm
    have hneg : (∫ x, kX (-x) • (-x)) = -(∫ x, kX x • x) := by
      simp_rw [hkX_even, smul_neg, integral_neg]
    have hsum : (2 : ℝ) • (∫ x, kX x • x) = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [heq, hneg]
      simp
    exact smul_eq_zero.mp hsum |>.resolve_left (by norm_num)
  exact ⟨hk_sm, hk_supp, hk_nn, hk_mass, hk_even, hk_cent, hk_bnd,
    hkX_cont, hkX_supp, hkX_nn, hkX_mass, hkX_even, hkX_cent, hkX_bnd⟩

end GalileanKernel

section SmoothingHelpers

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Phase" => WithLp 2 (V × V)
local notation "Z" => ℝ × P

theorem integrable_of_lintegral_ofReal_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hfin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ⊤) :
    Integrable f μ := by
  refine ⟨hf, ?_⟩
  change (∫⁻ x, ‖f x‖ₑ ∂μ) < ⊤
  refine (lintegral_congr_ae (hf0.mono fun x hx => ?_)).symm.trans_lt hfin
  rw [← ofReal_norm, Real.norm_of_nonneg hx]

private theorem withDensity_mul_of_pos_density {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {w : α → ℝ} (hwm : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    {g : α → ℝ} (hgm : Measurable g) :
    (μ.withDensity (fun x => ENNReal.ofReal (w x))).withDensity
      (fun x => ENNReal.ofReal (g x)) =
      μ.withDensity (fun x => ENNReal.ofReal (w x * g x)) := by
  rw [← withDensity_mul μ hwm.ennreal_ofReal hgm.ennreal_ofReal]
  refine withDensity_congr_ae (Eventually.of_forall fun x => ?_)
  change ENNReal.ofReal (w x) * ENNReal.ofReal (g x) = ENNReal.ofReal (w x * g x)
  rw [ENNReal.ofReal_mul (hw0 x)]

theorem integrable_of_compact_continuous_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    {R : ℝ} (r : E → ℝ) (hr_i : Integrable r volume)
    (hr_supp : ∀ x ∉ Metric.closedBall (0 : E) R, r x = 0)
    {φ : E → ℝ} (hφ : Continuous φ) :
    Integrable (fun x => r x * φ x) volume := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).bddAbove_image hφ.norm.continuousOn
  refine ((hr_i.norm).const_mul (max M 0)).mono'
    (hr_i.aestronglyMeasurable.mul hφ.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul]
  by_cases hx : x ∈ Metric.closedBall (0 : E) R
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM (mem_image_of_mem _ hx)).trans (le_max_left _ _))
      (norm_nonneg _)
  · rw [hr_supp x hx, norm_zero, zero_mul]
    simp

/-- Exact identity splitting `klDiv (r dx | w dx)` into Lebesgue differential
entropy `∫ r log r`, potential expectation `∫ r Φ`, and normalization constant `c₀`,
under compact support of `r`. -/
theorem klDiv_compact_withDensity_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    [IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (w x)))]
    {Φ : E → ℝ} (hΦ_cont : Continuous Φ) (c₀ : ℝ)
    (hlogw : ∀ x, -Real.log (w x) = Φ x + c₀)
    {R : ℝ} {r : E → ℝ} (hr_m : Measurable r) (hr0 : ∀ x, 0 ≤ r x)
    (hr_i : Integrable r volume) (hr_mass : (∫ x, r x) = 1)
    (hr_supp : ∀ x ∉ Metric.closedBall (0 : E) R, r x = 0)
    (hfin : klDiv (volume.withDensity (fun x => ENNReal.ofReal (r x)))
      (volume.withDensity (fun x => ENNReal.ofReal (w x))) ≠ ⊤) :
    Integrable (fun x => r x * Real.log (r x)) volume ∧
      (klDiv (volume.withDensity (fun x => ENNReal.ofReal (r x)))
        (volume.withDensity (fun x => ENNReal.ofReal (w x)))).toReal =
        (∫ x, r x * Real.log (r x)) + (∫ x, r x * Φ x) + c₀ := by
  let μ : Measure E := volume.withDensity (fun x => ENNReal.ofReal (w x))
  let g : E → ℝ := fun x => r x / w x
  have hg_m : Measurable g := hr_m.div hw_cont.measurable
  have hg0 (x : E) : 0 ≤ g x := div_nonneg (hr0 x) (hw_pos x).le
  have hwd_eq : μ.withDensity (fun x => ENNReal.ofReal (g x)) =
      volume.withDensity (fun x => ENNReal.ofReal (r x)) := by
    rw [withDensity_mul_of_pos_density volume hw_cont.measurable (fun x => (hw_pos x).le) hg_m]
    refine withDensity_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [g]
    rw [mul_div_cancel₀ _ (hw_pos x).ne']
  have hg_mass : (∫ x, g x ∂μ) = 1 := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw_cont.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [← hr_mass] using integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only [g]
      rw [ENNReal.toReal_ofReal (hw_pos x).le, smul_eq_mul, mul_div_cancel₀ _ (hw_pos x).ne'])
  have hglog_μ : Integrable (fun x => g x * Real.log (g x)) μ := by
    rw [← hwd_eq] at hfin
    exact (klDiv_withDensity_ofReal_ne_top_iff_integrable hg_m.aemeasurable
      (Eventually.of_forall hg0) hg_mass).mp hfin
  have h_w_glog : Integrable (fun x => w x * (g x * Real.log (g x))) volume := by
    rw [integrable_withDensity_iff_integrable_smul₀' hw_cont.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hglog_μ
    exact hglog_μ.congr (Eventually.of_forall fun x => by
      dsimp only; rw [ENNReal.toReal_ofReal (hw_pos x).le, smul_eq_mul])
  have hpot_int : Integrable (fun x => r x * Φ x) volume :=
    integrable_of_compact_continuous_mul r hr_i hr_supp hΦ_cont
  have hlog_eq (x : E) :
      r x * Real.log (r x) = w x * (g x * Real.log (g x)) - r x * (-Real.log (w x)) := by
    by_cases hx0 : r x = 0
    · simp [g, hx0]
    · have hrpos : 0 < r x := lt_of_le_of_ne (hr0 x) (Ne.symm hx0)
      dsimp only [g]
      rw [Real.log_div hrpos.ne' (hw_pos x).ne']
      field_simp [(hw_pos x).ne']
      ring
  have hlogw_int : Integrable (fun x => r x * (-Real.log (w x))) volume := by
    have heq : (fun x => r x * (-Real.log (w x))) = fun x => r x * Φ x + c₀ * r x := by
      ext x; rw [hlogw x]; ring
    rw [heq]
    exact hpot_int.add (hr_i.const_mul c₀)
  have hrlog_int : Integrable (fun x => r x * Real.log (r x)) volume :=
    (h_w_glog.sub hlogw_int).congr (Eventually.of_forall fun x => (hlog_eq x).symm)
  refine ⟨hrlog_int, ?_⟩
  rw [← hwd_eq] at hfin ⊢
  rw [toReal_klDiv_withDensity_ofReal hg_m.aemeasurable (Eventually.of_forall hg0) hg_mass hfin,
    integral_withDensity_eq_integral_toReal_smul₀ hw_cont.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have heq_w : (∫ x, (ENNReal.ofReal (w x)).toReal • (g x * Real.log (g x))) =
      ∫ x, (r x * Real.log (r x) + r x * Φ x) + c₀ * r x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hw_pos x).le, smul_eq_mul,
      show (r x * Real.log (r x) + r x * Φ x) + c₀ * r x =
        r x * Real.log (r x) + r x * (-Real.log (w x)) by rw [hlogw x]; ring,
      ← eq_sub_iff_add_eq.mp (hlog_eq x)]
  rw [heq_w,
    integral_add (f := fun x => r x * Real.log (r x) + r x * Φ x) (g := fun x => c₀ * r x)
      (hrlog_int.add hpot_int) (hr_i.const_mul c₀),
    integral_add (f := fun x => r x * Real.log (r x)) (g := fun x => r x * Φ x) hrlog_int hpot_int,
    integral_const_mul, hr_mass, mul_one]

/-- Converse entropy identity: if `r log r` is integrable and `r` is compactly
supported, then `klDiv (r dx | w dx) ≠ ⊤`. -/
theorem klDiv_compact_ne_top_of_integrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    [IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (w x)))]
    {Φ : E → ℝ} (hΦ_cont : Continuous Φ) (c₀ : ℝ)
    (hlogw : ∀ x, -Real.log (w x) = Φ x + c₀)
    {R : ℝ} {r : E → ℝ} (hr_m : Measurable r) (hr0 : ∀ x, 0 ≤ r x)
    (hr_i : Integrable r volume) (hr_mass : (∫ x, r x) = 1)
    (hr_supp : ∀ x ∉ Metric.closedBall (0 : E) R, r x = 0)
    (hrlog : Integrable (fun x => r x * Real.log (r x)) volume) :
    klDiv (volume.withDensity (fun x => ENNReal.ofReal (r x)))
      (volume.withDensity (fun x => ENNReal.ofReal (w x))) ≠ ⊤ := by
  let μ : Measure E := volume.withDensity (fun x => ENNReal.ofReal (w x))
  let g : E → ℝ := fun x => r x / w x
  have hg_m : Measurable g := hr_m.div hw_cont.measurable
  have hg0 (x : E) : 0 ≤ g x := div_nonneg (hr0 x) (hw_pos x).le
  have hwd_eq : μ.withDensity (fun x => ENNReal.ofReal (g x)) =
      volume.withDensity (fun x => ENNReal.ofReal (r x)) := by
    rw [withDensity_mul_of_pos_density volume hw_cont.measurable (fun x => (hw_pos x).le) hg_m]
    refine withDensity_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [g]
    rw [mul_div_cancel₀ _ (hw_pos x).ne']
  have hg_mass : (∫ x, g x ∂μ) = 1 := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw_cont.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [← hr_mass] using integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only [g]
      rw [ENNReal.toReal_ofReal (hw_pos x).le, smul_eq_mul, mul_div_cancel₀ _ (hw_pos x).ne'])
  have hpot_int : Integrable (fun x => r x * Φ x) volume :=
    integrable_of_compact_continuous_mul r hr_i hr_supp hΦ_cont
  have hlogw_int : Integrable (fun x => r x * (-Real.log (w x))) volume := by
    have heq : (fun x => r x * (-Real.log (w x))) = fun x => r x * Φ x + c₀ * r x := by
      ext x; rw [hlogw x]; ring
    rw [heq]
    exact hpot_int.add (hr_i.const_mul c₀)
  have h_w_glog : Integrable (fun x => w x * (g x * Real.log (g x))) volume := by
    have heq (x : E) :
        w x * (g x * Real.log (g x)) = r x * Real.log (r x) + r x * (-Real.log (w x)) := by
      by_cases hx0 : r x = 0
      · simp [g, hx0]
      · have hrpos : 0 < r x := lt_of_le_of_ne (hr0 x) (Ne.symm hx0)
        dsimp only [g]
        rw [Real.log_div hrpos.ne' (hw_pos x).ne']
        field_simp [(hw_pos x).ne']
        ring
    exact (hrlog.add hlogw_int).congr (Eventually.of_forall fun x => (heq x).symm)
  have hglog_μ : Integrable (fun x => g x * Real.log (g x)) μ := by
    rw [integrable_withDensity_iff_integrable_smul₀' hw_cont.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact h_w_glog.congr (Eventually.of_forall fun x => by
      dsimp only; rw [ENNReal.toReal_ofReal (hw_pos x).le, smul_eq_mul])
  rw [← hwd_eq]
  exact (klDiv_withDensity_ofReal_ne_top_iff_integrable hg_m.aemeasurable
    (Eventually.of_forall hg0) hg_mass).mpr hglog_μ

/-- Second-order potential increment bound under centered compactly supported
convolution on a compact base ball. -/
private theorem potential_convolution_taylor_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [Measure.IsNegInvariant (volume : Measure E)]
    {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    {R r₀ C_tay : ℝ} (_hR : 0 ≤ R) (_hr₀ : 0 ≤ r₀)
    (hTay : ∀ {r : ℝ}, 0 ≤ r → r ≤ r₀ →
      ∀ {k : E → ℝ}, Continuous k → HasCompactSupport k →
        (∀ y, 0 ≤ k y) → (∫ y, k y = 1) → (∫ y, k y • y = 0) →
        (∀ y ∈ Function.support k, ‖y‖ ≤ r) →
        ∀ z ∈ Metric.closedBall (0 : E) R, (∫ y, (Φ (z + y) - Φ z) * k y) ≤ C_tay * r ^ 2)
    {r_scale : ℝ} (hr_nn : 0 ≤ r_scale) (hr_le : r_scale ≤ r₀)
    {k : E → ℝ} (hk_cont : Continuous k) (hkc : HasCompactSupport k)
    (hk0 : ∀ y, 0 ≤ k y) (hkmass : ∫ y, k y = 1) (hkcent : ∫ y, k y • y = 0)
    (hksupp : ∀ y ∈ Function.support k, ‖y‖ ≤ r_scale)
    {ρ : E → ℝ} (hρ_i : Integrable ρ volume) (hρ0 : ∀ x, 0 ≤ ρ x) (hρmass : (∫ x, ρ x) = 1)
    (hρ_supp : ∀ x ∉ Metric.closedBall (0 : E) R, ρ x = 0) :
    (∫ z, (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z * Φ z) - (∫ x, ρ x * Φ x) ≤
      C_tay * r_scale ^ 2 := by
  have hki : Integrable k volume := hk_cont.integrable_of_hasCompactSupport hkc
  obtain ⟨rK, hrK⟩ := hkc.isCompact.isBounded.subset_closedBall 0
  let rK_nn : ℝ := max rK 0
  have hrK_bnd (y : E) (hy : y ∈ tsupport k) : ‖y‖ ≤ rK_nn :=
    (mem_closedBall_zero_iff.mp (hrK hy)).trans (le_max_left _ _)
  obtain ⟨MΦ, hMΦ⟩ := (isCompact_closedBall (0 : E) (R + rK_nn)).bddAbove_image
    hΦ.continuous.norm.continuousOn
  have hjoint : Integrable (fun p : E × E => k p.2 * (ρ p.1 * Φ (p.1 + p.2)))
      ((volume : Measure E).prod volume) := by
    have hprod_base : Integrable (fun p : E × E => ρ p.1 * k p.2) (volume.prod volume) :=
      hρ_i.mul_prod hki
    refine (hprod_base.norm.const_mul (max MΦ 0)).mono ?_ ?_
    · exact (hki.aestronglyMeasurable.comp_snd).mul
        ((hρ_i.aestronglyMeasurable.comp_fst).mul
          ((hΦ.continuous.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable))
    · filter_upwards with ⟨x, y⟩
      by_cases hxy : x ∈ Metric.closedBall (0 : E) R ∧ y ∈ tsupport k
      · have hsum_mem : x + y ∈ Metric.closedBall (0 : E) (R + rK_nn) := by
          rw [mem_closedBall_zero_iff]
          exact (norm_add_le x y).trans (add_le_add (mem_closedBall_zero_iff.mp hxy.1) (hrK_bnd y hxy.2))
        have hΦb : ‖Φ (x + y)‖ ≤ max MΦ 0 :=
          (hMΦ (mem_image_of_mem _ hsum_mem)).trans (le_max_left _ _)
        dsimp only
        rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (hk0 y),
          Real.norm_of_nonneg (hρ0 x), Real.norm_of_nonneg (le_max_right MΦ 0)]
        calc
          k y * (ρ x * ‖Φ (x + y)‖) = (ρ x * k y) * ‖Φ (x + y)‖ := by ring
          _ ≤ (ρ x * k y) * max MΦ 0 :=
            mul_le_mul_of_nonneg_left hΦb (mul_nonneg (hρ0 x) (hk0 y))
          _ = max MΦ 0 * ‖‖ρ x * k y‖‖ := by
            rw [norm_norm, Real.norm_of_nonneg (mul_nonneg (hρ0 x) (hk0 y))]; ring
      · rw [not_and_or] at hxy
        rcases hxy with hx | hy
        · simp [hρ_supp x hx]
        · rw [image_eq_zero_of_notMem_tsupport hy]
          simp
  have hmp_sub : MeasurePreserving (fun p : E × E => (p.1 - p.2, p.2))
      ((volume : Measure E).prod volume) ((volume : Measure E).prod volume) := by
    have hskew : MeasurePreserving (fun p : E × E => (p.1, p.2 - p.1))
        ((volume : Measure E).prod volume) ((volume : Measure E).prod volume) :=
      (MeasurePreserving.id volume).skew_product (measurable_snd.sub measurable_fst)
        (Eventually.of_forall fun x => (measurePreserving_sub_right volume x).map_eq)
    simpa only [Function.comp_def, Prod.swap] using
      (Measure.measurePreserving_swap (μ := (volume : Measure E)) (ν := volume)).comp
        (hskew.comp (Measure.measurePreserving_swap (μ := (volume : Measure E)) (ν := volume)))
  have hj_sub : Integrable (fun p : E × E => k p.2 * (ρ (p.1 - p.2) * Φ p.1))
      ((volume : Measure E).prod volume) := by
    have hcomp := hmp_sub.integrable_comp_of_integrable hjoint
    exact hcomp.congr (Eventually.of_forall fun p => by simp)
  have h1 : (∫ z, (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z * Φ z) =
      ∫ x, ρ x * ∫ y, Φ (x + y) * k y := by
    calc
      (∫ z, (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρ) z * Φ z) =
          ∫ z, ∫ y, k y * (ρ (z - y) * Φ z) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        change (∫ y, k y * ρ (z - y)) * Φ z = _
        rw [← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun y => by ring)
      _ = ∫ p : E × E, k p.2 * (ρ (p.1 - p.2) * Φ p.1) ∂(volume.prod volume) :=
        (integral_prod _ hj_sub).symm
      _ = ∫ p : E × E, k p.2 * (ρ p.1 * Φ (p.1 + p.2)) ∂(volume.prod volume) := by
        let h_sub_homeo : (E × E) ≃ₜ (E × E) :=
          { toFun := fun p => (p.1 - p.2, p.2)
            invFun := fun p => (p.1 + p.2, p.2)
            left_inv := fun p => by ext <;> simp
            right_inv := fun p => by ext <;> simp
            continuous_toFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd
            continuous_invFun := (continuous_fst.add continuous_snd).prodMk continuous_snd }
        rw [← hmp_sub.integral_comp h_sub_homeo.toMeasurableEquiv.measurableEmbedding
          (fun q : E × E => k q.2 * (ρ q.1 * Φ (q.1 + q.2)))]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        dsimp only [h_sub_homeo, Homeomorph.toMeasurableEquiv_coe]
        rw [sub_add_cancel]
      _ = ∫ x, ∫ y, k y * (ρ x * Φ (x + y)) := integral_prod _ hjoint
      _ = ∫ x, ρ x * ∫ y, Φ (x + y) * k y := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => by ring)
  have h2 : (∫ x, ρ x * Φ x) = ∫ x, ρ x * ∫ y, Φ x * k y := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [integral_const_mul, hkmass, mul_one]
  have hdiff_int1 : Integrable (fun x => ρ x * ∫ y, Φ (x + y) * k y) volume := by
    have heq : (fun x => ρ x * ∫ y, Φ (x + y) * k y) = fun x => ∫ y, k y * (ρ x * Φ (x + y)) := by
      ext x; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [heq]; exact hjoint.integral_prod_left
  have hdiff_int2 : Integrable (fun x => ρ x * ∫ y, Φ x * k y) volume := by
    have heq : (fun x => ρ x * ∫ y, Φ x * k y) = fun x => ρ x * Φ x := by
      ext x; rw [integral_const_mul, hkmass, mul_one]
    rw [heq]
    exact integrable_of_compact_continuous_mul ρ hρ_i hρ_supp hΦ.continuous
  rw [h1, h2, ← integral_sub hdiff_int1 hdiff_int2]
  have hpw_le (x : E) :
      ρ x * (∫ y, Φ (x + y) * k y) - ρ x * (∫ y, Φ x * k y) ≤ (C_tay * r_scale ^ 2) * ρ x := by
    by_cases hx : x ∈ Metric.closedBall (0 : E) R
    · have hi_a : Integrable (fun y => Φ (x + y) * k y) volume :=
        ((hΦ.continuous.comp (continuous_const.add continuous_id)).mul hk_cont).integrable_of_hasCompactSupport
          hkc.mul_left
      have hi_b : Integrable (fun y => Φ x * k y) volume := hki.const_mul (Φ x)
      rw [← mul_sub, ← integral_sub hi_a hi_b]
      have h_sub_eq : (∫ y, Φ (x + y) * k y - Φ x * k y) = ∫ y, (Φ (x + y) - Φ x) * k y :=
        integral_congr_ae (Eventually.of_forall fun y => by ring)
      rw [h_sub_eq]
      have htb := hTay hr_nn hr_le hk_cont hkc hk0 hkmass hkcent hksupp x hx
      simpa only [mul_comm (ρ x)] using mul_le_mul_of_nonneg_left htb (hρ0 x)
    · rw [hρ_supp x hx]; simp
  calc
    (∫ x, ρ x * (∫ y, Φ (x + y) * k y) - ρ x * (∫ y, Φ x * k y)) ≤
        ∫ x, (C_tay * r_scale ^ 2) * ρ x :=
      integral_mono (hdiff_int1.sub hdiff_int2) (hρ_i.const_mul _) hpw_le
    _ = C_tay * r_scale ^ 2 := by rw [integral_const_mul, hρmass, mul_one]

/-- Entropy Taylor bound (`eq:compactentropy`) for fixed `R` and time `t`:
convolving a compactly supported finite-entropy curve against the scaled
Galilean phase kernel increases total and spatial marginal relative entropy
by at most `C_R * ε^2`, uniformly in `t ∈ [0, T]` and `ε ∈ (0, 1]`. -/
private theorem galilean_entropy_taylor_bound
    (T : ℝ) (hT : 0 ≤ T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (R : ℝ) (hR : 0 ≤ R)
    (θ : P → ℝ) (hθ : ContDiff ℝ ∞ θ) (hcθ : HasCompactSupport θ)
    (hθ0 : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1) (hθeven : ∀ z, θ (-z) = θ z)
    (hθsupp : ∀ z ∈ Function.support θ, ‖z‖ ≤ 1)
    (νR : C(Icc 0 T, ProbabilityMeasure P)) (ρR : Z → ℝ)
    (hρR_m : Measurable ρR) (hρR_nn : ∀ p, 0 ≤ ρR p)
    (hρR_supp : ∀ p, p.2 ∉ Metric.closedBall (0 : P) R → ρR p = 0)
    (hρR_vol : ∀ t : Icc 0 T,
      (νR t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρR (t.1, z))))
    (hent_fin : ∀ t : Icc 0 T,
      klDiv (νR t : Measure P) ((gibbsMeasure volume U hZ).prod (stdGaussian V)) ≠ ⊤ ∧
      klDiv ((νR t : Measure P).fst) (gibbsMeasure volume U hZ) ≠ ⊤)
    (ρ_ε : ℝ → Z → ℝ)
    (hρ_ε_conv : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (t : Icc 0 T) (z : P),
      ρ_ε ε (t.1, z) =
        ((fun y : P => scaledPhaseKernel θ ε (y.1 - t.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => ρR (t.1, w))) z)
    (ν_ε : ∀ ε ∈ Ioc (0 : ℝ) 1, Icc 0 T → ProbabilityMeasure P)
    (hν_ε_vol : ∀ (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) (t : Icc 0 T),
      (ν_ε ε hε t : Measure P) =
        volume.withDensity (fun z => ENNReal.ofReal (ρ_ε ε (t.1, z)))) :
    let μ_X := gibbsMeasure volume U hZ
    let μ := μ_X.prod (stdGaussian V)
    ∃ C_R ≥ (0 : ℝ), ∀ (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) (t : Icc 0 T),
      klDiv (ν_ε ε hε t : Measure P) μ ≠ ⊤ ∧
      (klDiv (ν_ε ε hε t : Measure P) μ).toReal ≤
        (klDiv (νR t : Measure P) μ).toReal + C_R * ε ^ 2 ∧
      klDiv ((ν_ε ε hε t : Measure P).fst) μ_X ≠ ⊤ ∧
      (klDiv ((ν_ε ε hε t : Measure P).fst) μ_X).toReal ≤
        (klDiv ((νR t : Measure P).fst) μ_X).toReal + C_R * ε ^ 2 := by
  classical
  let μ_X := gibbsMeasure volume U hZ
  let μ := μ_X.prod (stdGaussian V)
  let w : P → ℝ := fun z =>
    (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * MetaMathlibExt.stdGaussianPDFReal z.2
  let w_X : V → ℝ := fun x => Real.exp (-U x) / ∫ y, Real.exp (-U y)
  have hw_pos : ∀ z : P, 0 < w z := gibbs_phase_density_pos U hZ
  have hw_cont : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hwX_pos : ∀ x : V, 0 < w_X x := gibbs_density_pos hZ
  have hwX_cont : Continuous w_X := (Real.continuous_exp.comp hU.continuous.neg).div_const _
  have hμ_eq : μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hμX_eq : μ_X = volume.withDensity (fun x => ENNReal.ofReal (w_X x)) := rfl
  have : IsProbabilityMeasure (volume.withDensity (fun z => ENNReal.ofReal (w z))) := by
    rw [← hμ_eq]; infer_instance
  have : IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (w_X x))) := by
    rw [← hμX_eq]; infer_instance
  let Φ : P → ℝ := fun z => U z.1 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2
  have hΦ_sm : ContDiff ℝ 2 Φ :=
    ((hU.of_le (by simp)).comp contDiff_fst).add
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd))
  have hUX_sm : ContDiff ℝ 2 U := hU.of_le (by simp)
  have hZ_pos : 0 < ∫ x : V, Real.exp (-U x) := integral_exp_pos hZ
  let c₀ : ℝ :=
    Real.log (∫ x : V, Real.exp (-U x)) -
      Real.log (((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹)
  let cX₀ : ℝ := Real.log (∫ y : V, Real.exp (-U y))
  have h_log_w (z : P) : -Real.log (w z) = Φ z + c₀ := by
    have h1 : 0 < Real.exp (-U z.1) / (∫ x : V, Real.exp (-U x)) := gibbs_density_pos hZ z.1
    have h2 : 0 < MetaMathlibExt.stdGaussianPDFReal z.2 := by
      unfold MetaMathlibExt.stdGaussianPDFReal; positivity
    have h3 : 0 < ((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin d))⁻¹ := by positivity
    dsimp only [w]
    rw [Real.log_mul h1.ne' h2.ne', Real.log_div (Real.exp_pos _).ne' hZ_pos.ne']
    dsimp only [MetaMathlibExt.stdGaussianPDFReal]
    rw [Real.log_mul h3.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    dsimp only [Φ, c₀]
    ring
  have h_log_wX (x : V) : -Real.log (w_X x) = U x + cX₀ := by
    dsimp only [w_X, cX₀]
    rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
    ring
  obtain ⟨C₁, _hC₁, hTay_P⟩ := centered_convolution_taylor_bound hΦ_sm
    (isCompact_closedBall (0 : P) R) (by positivity : 0 ≤ 1 + T)
  obtain ⟨C₂, _hC₂, hTay_V⟩ := centered_convolution_taylor_bound hUX_sm
    (isCompact_closedBall (0 : V) R) (by positivity : 0 ≤ 1 + T)
  let C_R : ℝ := max C₁ C₂ * (1 + T) ^ 2
  have hC_R : 0 ≤ C_R := mul_nonneg (le_trans _hC₁ (le_max_left _ _)) (sq_nonneg _)
  refine ⟨C_R, hC_R, fun ε hε t => ?_⟩
  have hk_props := scaledGalileanKernel_props hθ hcθ hθ0 hmass hθeven hθsupp hT t.2 hε.1 hε.2
  let k : P → ℝ := fun y => scaledPhaseKernel θ ε (y.1 - t.1 • y.2, y.2)
  let kX : V → ℝ := fun x => ∫ v, k (x, v)
  obtain ⟨hk_sm, hk_supp, hk_nn, hk_mass, _hk_even, hk_cent, hk_bnd,
    hkX_cont, hkX_supp, hkX_nn, hkX_mass, _hkX_even, hkX_cent, hkX_bnd⟩ := hk_props
  have hρRt_m : Measurable (fun z : P => ρR (t.1, z)) := hρR_m.comp measurable_prodMk_left
  have hρRt_nn (z : P) : 0 ≤ ρR (t.1, z) := hρR_nn (t.1, z)
  have hρRt_int : Integrable (fun z : P => ρR (t.1, z)) volume :=
    integrable_of_lintegral_ofReal_lt_top hρRt_m.aestronglyMeasurable
      (Eventually.of_forall hρRt_nn) (by
        rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hρR_vol t]
        exact measure_lt_top _ _)
  have hρRt_mass : (∫ z : P, ρR (t.1, z)) = 1 := by
    have h1 := congrArg (fun m : Measure P => (m univ).toReal) (hρR_vol t)
    rw [measure_univ, ENNReal.toReal_one, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hρRt_int (Eventually.of_forall hρRt_nn),
      ENNReal.toReal_ofReal (integral_nonneg hρRt_nn)] at h1
    exact h1.symm
  have hρRt_supp_ball (z : P) (hz : z ∉ Metric.closedBall (0 : P) R) : ρR (t.1, z) = 0 :=
    hρR_supp (t.1, z) hz
  have hρRt_supp : HasCompactSupport (fun z : P => ρR (t.1, z)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) R) fun z hz => by
      by_contra hnot
      exact hz (hρRt_supp_ball z hnot)
  have h_conv_eq (z : P) : ρ_ε ε (t.1, z) = (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => ρR (t.1, w))) z :=
    hρ_ε_conv ε hε t z
  have hρ_εt_m : Measurable (fun z : P => ρ_ε ε (t.1, z)) := by
    have heq : (fun z : P => ρ_ε ε (t.1, z)) = (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => ρR (t.1, w))) :=
      funext h_conv_eq
    rw [heq]
    exact (hk_supp.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hk_sm
      hρRt_int.locallyIntegrable).continuous.measurable
  have hρ_εt_nn (z : P) : 0 ≤ ρ_ε ε (t.1, z) := by
    rw [h_conv_eq]
    exact integral_nonneg fun y => smul_nonneg (hk_nn y) (hρRt_nn _)
  have hρ_εt_int : Integrable (fun z : P => ρ_ε ε (t.1, z)) volume := by
    have heq : (fun z : P => ρ_ε ε (t.1, z)) = (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => ρR (t.1, w))) :=
      funext h_conv_eq
    rw [heq]
    exact (hk_sm.continuous.integrable_of_hasCompactSupport hk_supp).integrable_convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hρRt_int
  have hρ_εt_mass : (∫ z : P, ρ_ε ε (t.1, z)) = 1 := by
    have h1 := congrArg (fun m : Measure P => (m univ).toReal) (hν_ε_vol ε hε t)
    rw [measure_univ, ENNReal.toReal_one, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hρ_εt_int (Eventually.of_forall hρ_εt_nn),
      ENNReal.toReal_ofReal (integral_nonneg hρ_εt_nn)] at h1
    exact h1.symm
  have hρ_εt_supp_ball (z : P) (hz : z ∉ Metric.closedBall (0 : P) (R + (1 + T) * ε)) :
      ρ_ε ε (t.1, z) = 0 := by
    rw [h_conv_eq]
    change (∫ y, k y * ρR (t.1, z - y)) = 0
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Function.support k
    · have hzm : z - y ∉ Metric.closedBall (0 : P) R := by
        intro hmem
        apply hz
        rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
        have heq : z = (z - y) + y := by abel
        calc
          ‖z‖ = ‖(z - y) + y‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ R + (1 + T) * ε := add_le_add hmem (hk_bnd y hy).2.2.1
      dsimp only
      simp [hρRt_supp_ball _ hzm]
    · simp [Function.notMem_support.mp hy]
  -- Phase-space entropy comparison
  have hR_kl := klDiv_compact_withDensity_eq hw_cont hw_pos hΦ_sm.continuous c₀ h_log_w
    hρRt_m hρRt_nn hρRt_int hρRt_mass hρRt_supp_ball
    (by rw [← hρR_vol t, ← hμ_eq]; exact (hent_fin t).1)
  have hjensen_P := integral_mul_log_convolution_le hk_sm.continuous hk_supp hk_nn hk_mass
    hρRt_m hρRt_supp hρRt_nn hρRt_int hR_kl.1
  have hε_log_int : Integrable (fun z : P => ρ_ε ε (t.1, z) * Real.log (ρ_ε ε (t.1, z))) volume :=
    hjensen_P.1.congr (Eventually.of_forall fun z => by dsimp only; rw [h_conv_eq])
  have hε_ne_top : klDiv (ν_ε ε hε t : Measure P) μ ≠ ⊤ := by
    rw [hν_ε_vol ε hε t, hμ_eq]
    exact klDiv_compact_ne_top_of_integrable hw_cont hw_pos hΦ_sm.continuous c₀ h_log_w
      hρ_εt_m hρ_εt_nn hρ_εt_int hρ_εt_mass hρ_εt_supp_ball hε_log_int
  have hε_kl := klDiv_compact_withDensity_eq hw_cont hw_pos hΦ_sm.continuous c₀ h_log_w
    hρ_εt_m hρ_εt_nn hρ_εt_int hρ_εt_mass hρ_εt_supp_ball
    (by rw [← hν_ε_vol ε hε t, ← hμ_eq]; exact hε_ne_top)
  have hpot_P : (∫ z : P, ρ_ε ε (t.1, z) * Φ z) - (∫ z : P, ρR (t.1, z) * Φ z) ≤
      C₁ * ((1 + T) * ε) ^ 2 := by
    have heq_f : (∫ z : P, ρ_ε ε (t.1, z) * Φ z) =
        ∫ z : P, (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => ρR (t.1, w))) z * Φ z :=
      integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [h_conv_eq])
    rw [heq_f]
    exact potential_convolution_taylor_le hΦ_sm hR (by positivity) hTay_P
      (mul_nonneg (by linarith [hT]) hε.1.le) (mul_le_of_le_one_right (by linarith [hT]) hε.2)
      hk_sm.continuous hk_supp hk_nn hk_mass hk_cent (fun y hy => (hk_bnd y hy).2.2.1)
      hρRt_int hρRt_nn hρRt_mass hρRt_supp_ball
  have htot_le : (klDiv (ν_ε ε hε t : Measure P) μ).toReal ≤
      (klDiv (νR t : Measure P) μ).toReal + C_R * ε ^ 2 := by
    have heq_R : (klDiv (νR t : Measure P) μ).toReal =
        (∫ z, ρR (t.1, z) * Real.log (ρR (t.1, z))) + (∫ z, ρR (t.1, z) * Φ z) + c₀ := by
      simpa only [← hρR_vol t, ← hμ_eq] using hR_kl.2
    have heq_ε : (klDiv (ν_ε ε hε t : Measure P) μ).toReal =
        (∫ z, ρ_ε ε (t.1, z) * Real.log (ρ_ε ε (t.1, z))) + (∫ z, ρ_ε ε (t.1, z) * Φ z) + c₀ := by
      simpa only [← hν_ε_vol ε hε t, ← hμ_eq] using hε_kl.2
    have hlog_le : (∫ z, ρ_ε ε (t.1, z) * Real.log (ρ_ε ε (t.1, z))) ≤
        ∫ z, ρR (t.1, z) * Real.log (ρR (t.1, z)) := by
      have heq_int : (∫ z, ρ_ε ε (t.1, z) * Real.log (ρ_ε ε (t.1, z))) =
          ∫ z, (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun w => ρR (t.1, w)) z *
            Real.log ((k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun w => ρR (t.1, w)) z) :=
        integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [h_conv_eq])
      rw [heq_int]
      exact hjensen_P.2
    have hC1_le : C₁ * ((1 + T) * ε) ^ 2 ≤ C_R * ε ^ 2 := by
      rw [mul_pow, show C₁ * ((1 + T) ^ 2 * ε ^ 2) = (C₁ * (1 + T) ^ 2) * ε ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (sq_nonneg _)) (sq_nonneg _)
    linarith
  -- Spatial marginal densities and entropy comparison
  let ρXR : V → ℝ := fun x => (∫⁻ v, ENNReal.ofReal (ρR (t.1, (x, v)))).toReal
  let ρXε : V → ℝ := fun x => (∫⁻ v, ENNReal.ofReal (ρ_ε ε (t.1, (x, v)))).toReal
  have hρXR_m : Measurable ρXR :=
    ((hρRt_m.comp (measurable_fst.prodMk measurable_snd)).ennreal_ofReal.lintegral_prod_right').ennreal_toReal
  have hρXε_m : Measurable ρXε :=
    ((hρ_εt_m.comp (measurable_fst.prodMk measurable_snd)).ennreal_ofReal.lintegral_prod_right').ennreal_toReal
  have hρXR_nn (x : V) : 0 ≤ ρXR x := ENNReal.toReal_nonneg
  have hρXε_nn (x : V) : 0 ≤ ρXε x := ENNReal.toReal_nonneg
  have hρRt_prod_int : Integrable (fun z : V × V => ρR (t.1, z)) (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hρRt_int
  have hρ_εt_prod_int : Integrable (fun z : V × V => ρ_ε ε (t.1, z)) (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hρ_εt_int
  have hρXR_ae : ∀ᵐ x ∂volume, ρXR x = ∫ v, ρR (t.1, (x, v)) := by
    filter_upwards [hρRt_prod_int.prod_right_ae] with x hx
    dsimp only [ρXR]
    rw [← ofReal_integral_eq_lintegral_ofReal hx (Eventually.of_forall fun v => hρRt_nn (x, v)),
      ENNReal.toReal_ofReal (integral_nonneg fun v => hρRt_nn (x, v))]
  have hρXε_ae : ∀ᵐ x ∂volume, ρXε x = ∫ v, ρ_ε ε (t.1, (x, v)) := by
    filter_upwards [hρ_εt_prod_int.prod_right_ae] with x hx
    dsimp only [ρXε]
    rw [← ofReal_integral_eq_lintegral_ofReal hx (Eventually.of_forall fun v => hρ_εt_nn (x, v)),
      ENNReal.toReal_ofReal (integral_nonneg fun v => hρ_εt_nn (x, v))]
  have hρXR_i : Integrable ρXR volume :=
    hρRt_prod_int.integral_prod_left.congr (hρXR_ae.mono fun _ hx => hx.symm)
  have hρXε_i : Integrable ρXε volume :=
    hρ_εt_prod_int.integral_prod_left.congr (hρXε_ae.mono fun _ hx => hx.symm)
  have hρXR_mass : (∫ x, ρXR x) = 1 := by
    rw [integral_congr_ae hρXR_ae, ← integral_prod _ hρRt_prod_int]
    have hvol : (volume.prod volume : Measure P) = volume := (Measure.volume_eq_prod V V).symm
    rw [hvol]; exact hρRt_mass
  have hρXε_mass : (∫ x, ρXε x) = 1 := by
    rw [integral_congr_ae hρXε_ae, ← integral_prod _ hρ_εt_prod_int]
    have hvol : (volume.prod volume : Measure P) = volume := (Measure.volume_eq_prod V V).symm
    rw [hvol]; exact hρ_εt_mass
  have hρXR_supp_ball (x : V) (hx : x ∉ Metric.closedBall (0 : V) R) : ρXR x = 0 := by
    have hzero : ∀ v : V, ρR (t.1, (x, v)) = 0 := fun v =>
      hρRt_supp_ball (x, v) fun hmem => by
        apply hx
        rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
        exact (le_max_left _ _).trans (by simpa [Prod.norm_def] using hmem)
    simp [ρXR, hzero]
  have hρXR_supp : HasCompactSupport ρXR :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) R) fun x hx => by
      by_contra hn; exact hx (hρXR_supp_ball x hn)
  have hρXε_supp_ball (x : V) (hx : x ∉ Metric.closedBall (0 : V) (R + (1 + T) * ε)) :
      ρXε x = 0 := by
    have hzero : ∀ v : V, ρ_ε ε (t.1, (x, v)) = 0 := fun v =>
      hρ_εt_supp_ball (x, v) fun hmem => by
        apply hx
        rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
        exact (le_max_left _ _).trans (by simpa [Prod.norm_def] using hmem)
    simp [ρXε, hzero]
  have hνR_fst : (νR t : Measure P).fst = volume.withDensity (fun x => ENNReal.ofReal (ρXR x)) := by
    rw [hρR_vol t, Measure.volume_eq_prod V V,
      fst_withDensity_eq_withDensity_lintegral hρRt_m.ennreal_ofReal]
    refine withDensity_congr_ae ?_
    filter_upwards [hρRt_prod_int.prod_right_ae] with x hx
    dsimp only [ρXR]
    rw [← ofReal_integral_eq_lintegral_ofReal hx (Eventually.of_forall fun v => hρRt_nn (x, v)),
      ENNReal.toReal_ofReal (integral_nonneg fun v => hρRt_nn (x, v))]
  have hνε_fst : (ν_ε ε hε t : Measure P).fst =
      volume.withDensity (fun x => ENNReal.ofReal (ρXε x)) := by
    rw [hν_ε_vol ε hε t, Measure.volume_eq_prod V V,
      fst_withDensity_eq_withDensity_lintegral hρ_εt_m.ennreal_ofReal]
    refine withDensity_congr_ae ?_
    filter_upwards [hρ_εt_prod_int.prod_right_ae] with x hx
    dsimp only [ρXε]
    rw [← ofReal_integral_eq_lintegral_ofReal hx (Eventually.of_forall fun v => hρ_εt_nn (x, v)),
      ENNReal.toReal_ofReal (integral_nonneg fun v => hρ_εt_nn (x, v))]
  have hconv_marg_ae : (kX ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρXR) =ᵐ[volume] ρXε := by
    obtain ⟨MkX, hMkX⟩ := hkX_supp.isCompact.bddAbove_image hkX_cont.norm.continuousOn
    filter_upwards [hρXε_ae] with x hx_eq
    have hk_v_int (y : P) : Integrable (fun v : V => k (x - y.1, v - y.2)) volume := by
      have hk_cont_v : Continuous (fun v => k (x - y.1, v - y.2)) :=
        hk_sm.continuous.comp (continuous_const.prodMk (continuous_id.sub continuous_const))
      have hk_supp_v : HasCompactSupport (fun v => k (x - y.1, v - y.2)) := by
        have hemb : IsClosedEmbedding (fun v : V => (x - y.1, v - y.2)) :=
          (show Function.LeftInverse (fun z : P => z.2 + y.2) _ from fun _ => by simp).isClosedEmbedding
            (continuous_snd.add continuous_const)
            (continuous_const.prodMk (continuous_id.sub continuous_const))
        exact hk_supp.comp_isClosedEmbedding hemb
      exact hk_cont_v.integrable_of_hasCompactSupport hk_supp_v
    have hkX_bnd_x (y₁ : V) : kX (x - y₁) ≤ max MkX 0 := by
      by_cases hm : x - y₁ ∈ tsupport kX
      · exact (le_abs_self _).trans ((hMkX (mem_image_of_mem _ hm)).trans (le_max_left _ _))
      · rw [image_eq_zero_of_notMem_tsupport hm]; exact le_max_right _ _
    have hprod_x : Integrable (fun q : V × P => k (x - q.2.1, q.1 - q.2.2) * ρR (t.1, q.2))
        ((volume : Measure V).prod volume) := by
      have hm : AEStronglyMeasurable
          (fun q : V × P => k (x - q.2.1, q.1 - q.2.2) * ρR (t.1, q.2)) (volume.prod volume) :=
        ((hk_sm.continuous.comp ((continuous_const.sub continuous_snd.fst).prodMk
          (continuous_fst.sub continuous_snd.snd))).aestronglyMeasurable).mul
          (hρRt_m.aestronglyMeasurable.comp_snd)
      rw [integrable_prod_iff' hm]
      refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
      · change Integrable (fun v : V => k (x - y.1, v - y.2) * ρR (t.1, y)) volume
        exact (hk_v_int y).mul_const (ρR (t.1, y))
      refine ((hρRt_int.norm).const_mul (max MkX 0)).mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact ((hkX_cont.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable.mul
          hρRt_int.norm.aestronglyMeasurable).congr (Eventually.of_forall fun y => by
            dsimp only
            have heq : (fun v => ‖k (x - y.1, v - y.2) * ρR (t.1, y)‖) =
                fun v => k (x - y.1, v - y.2) * ‖ρR (t.1, y)‖ := by
              ext v; rw [norm_mul, Real.norm_of_nonneg (hk_nn _)]
            rw [heq, integral_mul_const,
              integral_sub_right_eq_self (fun v => k (x - y.1, v)) y.2]
            rfl)
      · have heq : (∫ v, ‖k (x - y.1, v - y.2) * ρR (t.1, y)‖) =
            ‖ρR (t.1, y)‖ * kX (x - y.1) := by
          have heq_n : (fun v => ‖k (x - y.1, v - y.2) * ρR (t.1, y)‖) =
              fun v => k (x - y.1, v - y.2) * ‖ρR (t.1, y)‖ := by
            ext v; rw [norm_mul, Real.norm_of_nonneg (hk_nn _)]
          rw [integral_congr_ae (Eventually.of_forall fun v => congrFun heq_n v),
            integral_mul_const, integral_sub_right_eq_self (fun v => k (x - y.1, v)) y.2]
          exact mul_comm _ _
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), heq, mul_comm]
        exact mul_le_mul_of_nonneg_right (hkX_bnd_x y.1) (norm_nonneg _)
    rw [hx_eq]
    have hsw : (∫ v, ρ_ε ε (t.1, (x, v))) =
        ∫ y : P, ∫ v : V, k (x - y.1, v - y.2) * ρR (t.1, y) := by
      have heq_v (v : V) : ρ_ε ε (t.1, (x, v)) = ∫ y : P, k (x - y.1, v - y.2) * ρR (t.1, y) := by
        rw [h_conv_eq (x, v), convolution_lsmul,
          ← integral_sub_left_eq_self (fun y : P => k (x - y.1, v - y.2) * ρR (t.1, y)) volume (x, v)]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [smul_eq_mul, sub_sub_cancel]
      simp_rw [heq_v]
      exact integral_integral_swap (f := fun v y => k (x - y.1, v - y.2) * ρR (t.1, y)) hprod_x
    rw [hsw]
    have h_inner (y : P) : (∫ v : V, k (x - y.1, v - y.2) * ρR (t.1, y)) = kX (x - y.1) * ρR (t.1, y) := by
      rw [integral_mul_const, integral_sub_right_eq_self (fun v => k (x - y.1, v)) y.2]
    simp_rw [h_inner]
    rw [convolution_lsmul]
    simp_rw [smul_eq_mul]
    rw [← integral_sub_left_eq_self (fun y₁ : V => kX y₁ * ρXR (x - y₁)) volume x]
    have heq_l : (∫ y₁ : V, kX (x - y₁) * ρXR (x - (x - y₁))) =
        ∫ y₁ : V, kX (x - y₁) * ρXR y₁ := by
      refine integral_congr_ae (Eventually.of_forall fun y₁ => ?_)
      dsimp only
      rw [sub_sub_cancel]
    rw [heq_l]
    have h_prod_kX : Integrable (fun y : V × V => kX (x - y.1) * ρR (t.1, y)) (volume.prod volume) := by
      refine ((hρRt_prod_int.norm).const_mul (max MkX 0)).mono' ?_ ?_
      · exact ((hkX_cont.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable).mul
          hρRt_prod_int.aestronglyMeasurable
      · filter_upwards with ⟨y₁, y₂⟩
        rw [norm_mul, Real.norm_of_nonneg (hkX_nn _)]
        exact mul_le_mul_of_nonneg_right (hkX_bnd_x y₁) (norm_nonneg _)
    have hvol : (volume.prod volume : Measure P) = volume := (Measure.volume_eq_prod V V).symm
    rw [← hvol, integral_prod _ h_prod_kX]
    refine integral_congr_ae ?_
    filter_upwards [hρXR_ae] with y₁ hy₁
    rw [hy₁, integral_const_mul]
  have hRX_kl := klDiv_compact_withDensity_eq hwX_cont hwX_pos hU.continuous cX₀ h_log_wX
    hρXR_m hρXR_nn hρXR_i hρXR_mass hρXR_supp_ball
    (by rw [← hνR_fst, ← hμX_eq]; exact (hent_fin t).2)
  have hjensen_V := integral_mul_log_convolution_le hkX_cont hkX_supp hkX_nn hkX_mass
    hρXR_m hρXR_supp hρXR_nn hρXR_i hRX_kl.1
  have hεX_log_int : Integrable (fun x : V => ρXε x * Real.log (ρXε x)) volume :=
    hjensen_V.1.congr (hconv_marg_ae.mono fun x hx => by dsimp only; rw [hx])
  have hεX_ne_top : klDiv ((ν_ε ε hε t : Measure P).fst) μ_X ≠ ⊤ := by
    rw [hνε_fst, hμX_eq]
    exact klDiv_compact_ne_top_of_integrable hwX_cont hwX_pos hU.continuous cX₀ h_log_wX
      hρXε_m hρXε_nn hρXε_i hρXε_mass hρXε_supp_ball hεX_log_int
  have hεX_kl := klDiv_compact_withDensity_eq hwX_cont hwX_pos hU.continuous cX₀ h_log_wX
    hρXε_m hρXε_nn hρXε_i hρXε_mass hρXε_supp_ball
    (by rw [← hνε_fst, ← hμX_eq]; exact hεX_ne_top)
  have hpot_V : (∫ x : V, ρXε x * U x) - (∫ x : V, ρXR x * U x) ≤ C₂ * ((1 + T) * ε) ^ 2 := by
    have heq_f : (∫ x : V, ρXε x * U x) =
        ∫ x : V, (kX ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρXR) x * U x :=
      integral_congr_ae (hconv_marg_ae.mono fun x hx => by dsimp only; rw [hx])
    rw [heq_f]
    exact potential_convolution_taylor_le hUX_sm hR (by positivity) hTay_V
      (mul_nonneg (by linarith [hT]) hε.1.le) (mul_le_of_le_one_right (by linarith [hT]) hε.2)
      hkX_cont hkX_supp hkX_nn hkX_mass hkX_cent hkX_bnd
      hρXR_i hρXR_nn hρXR_mass hρXR_supp_ball
  have hmarg_le : (klDiv ((ν_ε ε hε t : Measure P).fst) μ_X).toReal ≤
      (klDiv ((νR t : Measure P).fst) μ_X).toReal + C_R * ε ^ 2 := by
    have heq_R : (klDiv ((νR t : Measure P).fst) μ_X).toReal =
        (∫ x, ρXR x * Real.log (ρXR x)) + (∫ x, ρXR x * U x) + cX₀ := by
      simpa only [← hνR_fst, ← hμX_eq] using hRX_kl.2
    have heq_ε : (klDiv ((ν_ε ε hε t : Measure P).fst) μ_X).toReal =
        (∫ x, ρXε x * Real.log (ρXε x)) + (∫ x, ρXε x * U x) + cX₀ := by
      simpa only [← hνε_fst, ← hμX_eq] using hεX_kl.2
    have hlog_le : (∫ x, ρXε x * Real.log (ρXε x)) ≤ ∫ x, ρXR x * Real.log (ρXR x) := by
      have heq_conv : (∫ x, ρXε x * Real.log (ρXε x)) =
          ∫ x, (kX ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρXR) x *
            Real.log ((kX ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ρXR) x) :=
        integral_congr_ae (hconv_marg_ae.mono fun x hx => by simp [hx])
      rw [heq_conv]
      exact hjensen_V.2
    have hC2_le : C₂ * ((1 + T) * ε) ^ 2 ≤ C_R * ε ^ 2 := by
      rw [mul_pow, show C₂ * ((1 + T) ^ 2 * ε ^ 2) = (C₂ * (1 + T) ^ 2) * ε ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (sq_nonneg _)) (sq_nonneg _)
    linarith
  exact ⟨hε_ne_top, htot_le, hεX_ne_top, hmarg_le⟩

/-- Conclusions 3, 4, and 5 of Galilean smoothing: weighted space-time `L¹`
density convergence, space-time `L¹` current convergence, and quadratic action
convergence as `ε → 0⁺`. -/
private theorem galilean_L1_and_action_tendsto
    (T : ℝ) (hT : 0 ≤ T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (θ : P → ℝ) (hθ : ContDiff ℝ ∞ θ) (hcθ : HasCompactSupport θ)
    (hθ0 : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1)
    (R₁ : ℝ) (hR₁ : 0 ≤ R₁)
    (ρR : Z → ℝ) (FR : Z → V)
    (hρR_i : Integrable ρR (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume))
    (hρR_nn : ∀ p, 0 ≤ ρR p)
    (hFR_m : AEStronglyMeasurable FR (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume))
    (h_act_fin : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p)) < ⊤)
    (ρ_ε : ℝ → Z → ℝ) (F_ε : ℝ → Z → V)
    (hρ_ε_conv : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (t : ℝ) (z : P), t ∈ Ioo 0 T →
      ρ_ε ε (t, z) =
        ((fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => ρR (t, w))) z)
    (hF_ε_conv : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (t : ℝ) (z : P), t ∈ Ioo 0 T →
      F_ε ε (t, z) =
        ((fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => FR (t, w))) z +
          ρ_ε ε (t, z) • gradient U z.1 -
          ((fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
            (fun w => ρR (t, w) • gradient U w.1)) z)
    (hρR_supp : ∀ p, p.2 ∉ Metric.closedBall (0 : P) R₁ → ρR p = 0 ∧ FR p = 0)
    (hρ_ε_supp : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ p : Z,
      (p.1 ∈ Ioo 0 T → p.2 ∉ Metric.closedBall (0 : P) R₁ → ρ_ε ε p = 0) ∧
      (p.2 ∉ Metric.closedBall (0 : P) R₁ → F_ε ε p = 0))
    (hρ_ε_nn : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ p, 0 ≤ ρ_ε ε p)
    (h_ε_vac : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ p, ρ_ε ε p = 0 → F_ε ε p = 0)
    (h_R_vac : ∀ p, ρR p = 0 → FR p = 0)
    (hρ_ε_m : ∀ ε ∈ Ioc (0 : ℝ) 1, Measurable (ρ_ε ε))
    (hF_ε_i : ∀ ε ∈ Ioc (0 : ℝ) 1,
      Integrable (F_ε ε) (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume))
    (h_ε_act_fin : ∀ ε ∈ Ioc (0 : ℝ) 1,
      (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F_ε ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε ε p)) < ⊤) :
    Tendsto (fun ε : ℝ => ∫ p in Ioo 0 T ×ˢ (univ : Set P),
      (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_ε ε p - ρR p|) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε : ℝ => ∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖F_ε ε p - FR p‖) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε : ℝ => (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖F_ε ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε ε p)).toReal) (𝓝[>] 0)
      (𝓝 (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p)).toReal) := by
  let ν := (volume : Measure ℝ).restrict (Ioo 0 T)
  let μ := ν.prod (volume : Measure P)
  let Q_R : Set P := Metric.closedBall (0 : P) R₁
  let μQ := ν.prod ((volume : Measure P).restrict Q_R)
  have hQ_comp : IsCompact Q_R := isCompact_closedBall 0 R₁
  have hmeas_st : (volume : Measure Z).restrict (Ioo 0 T ×ˢ (univ : Set P)) = μ := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hμQ_eq : μ.restrict (univ ×ˢ Q_R) = μQ := by
    dsimp [μ, μQ]
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc (0 : ℝ) 1 := by
    have hlt : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
      (eventually_lt_nhds (show (0 : ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hlt] with ε h0 h1
    exact ⟨h0, h1.le⟩
  have hwt_L1 : Tendsto (fun ε : ℝ => ∫ p in Ioo 0 T ×ˢ (univ : Set P),
      (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_ε ε p - ρR p|) (𝓝[>] 0) (𝓝 0) := by
    have hraw := tendsto_integral_norm_scaled_galilean_convolution (ν := ν) hθ.continuous hcθ hθ0
      hmass hρR_i
    have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        0 ≤ ∫ p in Ioo 0 T ×ˢ (univ : Set P),
          (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_ε ε p - ρR p| :=
      Eventually.of_forall fun _ => setIntegral_nonneg (measurableSet_Ioo.prod MeasurableSet.univ)
        fun _ _ => mul_nonneg (by positivity) (abs_nonneg _)
    have hupper : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ∫ p in Ioo 0 T ×ˢ (univ : Set P),
          (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_ε ε p - ρR p| ≤
        (1 + 2 * R₁ ^ 2) * ∫ z : Z,
          ‖((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => ρR (z.1, w))) z.2 - ρR z‖ ∂μ := by
      filter_upwards [hsmall] with ε hε
      have hk_int : Integrable (scaledPhaseKernel θ ε) volume :=
        integrable_scaledPhaseKernel (hθ.continuous.integrable_of_hasCompactSupport hcθ) hε.1
      have hconv_i : Integrable (fun z : Z =>
          ((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => ρR (z.1, w))) z.2) μ := by
        simpa only [scaledPhaseKernel] using integrable_galilean_convolution hk_int hρR_i
      have h_eq : (∫ p in Ioo 0 T ×ˢ (univ : Set P),
          (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_ε ε p - ρR p|) ≤
          ∫ z : Z, (1 + 2 * R₁ ^ 2) *
            ‖((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => ρR (z.1, w))) z.2 - ρR z‖ ∂μ := by
        rw [hmeas_st]
        have h_eq_integrand : ∀ᵐ z : Z ∂μ,
            (1 + ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2) * |ρ_ε ε z - ρR z| ≤
              (1 + 2 * R₁ ^ 2) *
                ‖((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
                  ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => ρR (z.1, w))) z.2 - ρR z‖ := by
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
            with z hz
          have hconv_z : ρ_ε ε z =
              ((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
                ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => ρR (z.1, w))) z.2 := by
            simpa only [scaledPhaseKernel] using hρ_ε_conv ε hε z.1 z.2 hz
          rw [← hconv_z, Real.norm_eq_abs]
          by_cases hmem : z.2 ∈ Q_R
          · rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
            have h1 : ‖z.2.1‖ ≤ R₁ := (le_max_left _ _).trans hmem
            have h2 : ‖z.2.2‖ ≤ R₁ := (le_max_right _ _).trans hmem
            exact mul_le_mul_of_nonneg_right
              (by nlinarith [norm_nonneg z.2.1, norm_nonneg z.2.2]) (abs_nonneg _)
          · rw [(hρ_ε_supp ε hε z).1 hz hmem, (hρR_supp z hmem).1, sub_zero, abs_zero,
              mul_zero, mul_zero]
        have h_lhs_i : Integrable (fun z : Z => (1 + ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2) * |ρ_ε ε z - ρR z|) μ := by
          refine (((hconv_i.sub hρR_i).norm.const_mul (1 + 2 * R₁ ^ 2))).mono' ?_ ?_
          · exact ((measurable_const.add ((continuous_fst.comp continuous_snd).norm.pow 2 |>.measurable)).add
              ((continuous_snd.comp continuous_snd).norm.pow 2 |>.measurable)).aestronglyMeasurable.mul
              (((hρ_ε_m ε hε).aestronglyMeasurable.sub hρR_i.aestronglyMeasurable).norm)
          · filter_upwards [h_eq_integrand] with z hz
            rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
            exact hz
        exact integral_mono_ae h_lhs_i (((hconv_i.sub hρR_i).norm).const_mul _) h_eq_integrand
      rw [integral_const_mul] at h_eq
      exact h_eq
    exact squeeze_zero' hbound hupper (by simpa only [mul_zero] using hraw.const_mul (1 + 2 * R₁ ^ 2))
  have hcur_L1 : Tendsto (fun ε : ℝ => ∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖F_ε ε p - FR p‖)
      (𝓝[>] 0) (𝓝 0) := by
    have hfin_ne : (∫⁻ z : Z, (‖FR z‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR z) ∂μ) ≠ ⊤ := by
      rw [← hmeas_st]; exact h_act_fin.ne
    have hraw := (eventually_integrable_and_tendsto_galilean_current_local_zero_right
      hU hθ.continuous hcθ hθ0 hmass hQ_comp hT hρR_i (Eventually.of_forall hρR_nn) hFR_m hfin_ne).2.2
    refine hraw.congr' ?_
    filter_upwards [hsmall] with ε hε
    have heq_Q : (∫ z : Z,
        ‖((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => FR (z.1, w))) z.2 +
          ((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => ρR (z.1, w))) z.2 • gradient U z.2.1 -
          ((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => ρR (z.1, w) • gradient U w.1)) z.2 -
          FR z‖ ∂μQ) =
        ∫ z : Z, ‖F_ε ε z - FR z‖ ∂μQ := by
      refine integral_congr_ae ?_
      have hμQ_le : μQ ≤ μ := Measure.prod_mono le_rfl Measure.restrict_le_self
      filter_upwards [ae_mono hμQ_le
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo))] with z hz
      have hρz : ρ_ε ε z =
          ((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => ρR (z.1, w))) z.2 := by
        simpa only [scaledPhaseKernel] using hρ_ε_conv ε hε z.1 z.2 hz
      have hFz : F_ε ε z =
          ((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => FR (z.1, w))) z.2 +
          ρ_ε ε z • gradient U z.2.1 -
          ((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => ρR (z.1, w) • gradient U w.1)) z.2 := by
        simpa only [scaledPhaseKernel] using hF_ε_conv ε hε z.1 z.2 hz
      rw [hFz, hρz]
    rw [heq_Q, ← hμQ_eq, setIntegral_eq_integral_of_forall_compl_eq_zero, hmeas_st]
    intro z hz
    have hnot : z.2 ∉ Q_R := fun hm => hz ⟨mem_univ _, hm⟩
    rw [(hρ_ε_supp ε hε z).2 hnot, (hρR_supp z hnot).2, sub_zero, norm_zero]
  have hact_tend : Tendsto (fun ε : ℝ => (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖F_ε ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε ε p)).toReal) (𝓝[>] 0)
      (𝓝 (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p)).toReal) := by
    have hfin_ne : (∫⁻ z : Z, (‖FR z‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR z) ∂μ) ≠ ⊤ := by
      rw [← hmeas_st]; exact h_act_fin.ne
    have h_l2 := tendsto_normalized_galilean_corrected_current_zero_right
      hU hθ.continuous hcθ hθ0 hmass hQ_comp hT hρR_i (Eventually.of_forall hρR_nn) hFR_m hfin_ne
    let X_ε : ℝ → Z → V := fun ε z => (Real.sqrt (ρ_ε ε z))⁻¹ • F_ε ε z
    let X_R : Z → V := fun z => (Real.sqrt (ρR z))⁻¹ • FR z
    have h_l2' : Tendsto (fun ε => eLpNorm (fun z => X_ε ε z - X_R z) 2 μQ) (𝓝[>] 0) (𝓝 0) := by
      refine h_l2.congr' ?_
      filter_upwards [hsmall] with ε hε
      refine eLpNorm_congr_ae ?_
      have hμQ_le : μQ ≤ μ := Measure.prod_mono le_rfl Measure.restrict_le_self
      filter_upwards [ae_mono hμQ_le
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo))] with z hz
      have hρz : ρ_ε ε z =
          ((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => ρR (z.1, w))) z.2 := by
        simpa only [scaledPhaseKernel] using hρ_ε_conv ε hε z.1 z.2 hz
      have hFz : F_ε ε z =
          ((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => FR (z.1, w))) z.2 +
          ρ_ε ε z • gradient U z.2.1 -
          ((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => ρR (z.1, w) • gradient U w.1)) z.2 := by
        simpa only [scaledPhaseKernel] using hF_ε_conv ε hε z.1 z.2 hz
      dsimp only [X_ε, X_R]; rw [← hρz, ← hFz]
    have hXR_act_eq : (eLpNorm X_R 2 μQ) ^ (2 : ℝ) =
        ∫⁻ p in Ioo 0 T ×ˢ (univ : Set P), (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p) := by
      have hm_XR : AEStronglyMeasurable X_R μQ :=
        ((hρR_i.aestronglyMeasurable.mono_measure
          (Measure.prod_mono le_rfl Measure.restrict_le_self)).aemeasurable.sqrt.inv.aestronglyMeasurable).smul
          (hFR_m.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
      rw [eLpNorm_two_eq_lintegral_norm_sq_rpow hm_XR, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      have hqa := lintegral_real_action_eq_lintegral_norm_sq (μ := μQ)
        (Eventually.of_forall hρR_nn) (Eventually.of_forall h_R_vac)
      rw [← hqa, ← hμQ_eq]
      have h_eq1 : (∫⁻ p in univ ×ˢ Q_R, quadraticAction (ρR p).toNNReal (FR p) ∂μ) =
          ∫⁻ p, quadraticAction (ρR p).toNNReal (FR p) ∂μ := by
        rw [← lintegral_indicator (MeasurableSet.univ.prod hQ_comp.measurableSet)]
        refine lintegral_congr fun p => ?_
        by_cases hp : p ∈ univ ×ˢ Q_R
        · simp [hp]
        · have hnot : p.2 ∉ Q_R := fun hm => hp ⟨mem_univ _, hm⟩
          simp [hp, (hρR_supp p hnot).2, quadraticAction]
      rw [h_eq1, ← hmeas_st]
      rfl
    have hXε_act_eq (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) :
        (eLpNorm (X_ε ε) 2 μQ) ^ (2 : ℝ) =
          ∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
            (‖F_ε ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε ε p) := by
      have hm_Xε : AEStronglyMeasurable (X_ε ε) μQ :=
        (((hρ_ε_m ε hε).aestronglyMeasurable.mono_measure
          (Measure.prod_mono le_rfl Measure.restrict_le_self)).aemeasurable.sqrt.inv.aestronglyMeasurable).smul
          ((hF_ε_i ε hε).aestronglyMeasurable.mono_measure
            (Measure.prod_mono le_rfl Measure.restrict_le_self))
      rw [eLpNorm_two_eq_lintegral_norm_sq_rpow hm_Xε, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      have hqa := lintegral_real_action_eq_lintegral_norm_sq (μ := μQ)
        (Eventually.of_forall (hρ_ε_nn ε hε)) (Eventually.of_forall (h_ε_vac ε hε))
      rw [← hqa, ← hμQ_eq]
      have h_eq1 : (∫⁻ p in univ ×ˢ Q_R, quadraticAction (ρ_ε ε p).toNNReal (F_ε ε p) ∂μ) =
          ∫⁻ p, quadraticAction (ρ_ε ε p).toNNReal (F_ε ε p) ∂μ := by
        rw [← lintegral_indicator (MeasurableSet.univ.prod hQ_comp.measurableSet)]
        refine lintegral_congr fun p => ?_
        by_cases hp : p ∈ univ ×ˢ Q_R
        · simp [hp]
        · have hnot : p.2 ∉ Q_R := fun hm => hp ⟨mem_univ _, hm⟩
          simp [hp, (hρ_ε_supp ε hε p).2 hnot, quadraticAction]
      rw [h_eq1, ← hmeas_st]
      rfl
    have hXR_ne_top : eLpNorm X_R 2 μQ ≠ ⊤ := by
      intro htop
      have : (eLpNorm X_R 2 μQ) ^ (2 : ℝ) = ⊤ := by rw [htop, ENNReal.top_rpow_of_pos (by norm_num)]
      rw [hXR_act_eq] at this
      exact h_act_fin.ne this
    have hXε_ne_top (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) : eLpNorm (X_ε ε) 2 μQ ≠ ⊤ := by
      intro htop
      have : (eLpNorm (X_ε ε) 2 μQ) ^ (2 : ℝ) = ⊤ := by rw [htop, ENNReal.top_rpow_of_pos (by norm_num)]
      rw [hXε_act_eq ε hε] at this
      exact (h_ε_act_fin ε hε).ne this
    have h_l2_toReal : Tendsto (fun ε => (eLpNorm (X_ε ε) 2 μQ).toReal)
        (𝓝[>] 0) (𝓝 (eLpNorm X_R 2 μQ).toReal) := by
      have htend_diff : Tendsto (fun ε => (eLpNorm (fun z => X_ε ε z - X_R z) 2 μQ).toReal)
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [ENNReal.toReal_zero, Function.comp_def] using
          (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp h_l2'
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        ?_ htend_diff)
      have h_lt_top : ∀ᶠ ε : ℝ in 𝓝[>] 0, eLpNorm (fun z => X_ε ε z - X_R z) 2 μQ < ⊤ :=
        h_l2'.eventually (eventually_lt_nhds (by simp : (0 : ℝ≥0∞) < ⊤))
      filter_upwards [hsmall, h_lt_top] with ε hε hdt
      have h1 : eLpNorm (X_ε ε) 2 μQ ≤ eLpNorm X_R 2 μQ + eLpNorm (fun z => X_ε ε z - X_R z) 2 μQ := by
        have heq : X_ε ε = X_R + fun z => X_ε ε z - X_R z := by ext z; simp
        conv_lhs => rw [heq]
        exact eLpNorm_add_le (f := X_R) (g := fun z => X_ε ε z - X_R z) (by norm_num)
      have h2 : eLpNorm X_R 2 μQ ≤ eLpNorm (X_ε ε) 2 μQ + eLpNorm (fun z => X_ε ε z - X_R z) 2 μQ := by
        have heq : X_R = X_ε ε + -(fun z => X_ε ε z - X_R z) := by ext z; simp
        conv_lhs => rw [heq]
        exact (eLpNorm_add_le (f := X_ε ε) (g := -(fun z => X_ε ε z - X_R z)) (by norm_num)).trans_eq
          (by rw [eLpNorm_neg])
      have h1r := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hXR_ne_top, hdt.ne⟩) h1).trans_eq
        (ENNReal.toReal_add hXR_ne_top hdt.ne)
      have h2r := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hXε_ne_top ε hε, hdt.ne⟩) h2).trans_eq
        (ENNReal.toReal_add (hXε_ne_top ε hε) hdt.ne)
      rw [Real.norm_eq_abs, abs_sub_le_iff]
      exact ⟨by linarith, by linarith⟩
    have hsq := h_l2_toReal.pow 2
    have hlim_eq : (eLpNorm X_R 2 μQ).toReal ^ 2 =
        (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P), (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p)).toReal := by
      rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, show ((2 : ℕ) : ℝ) = 2 by rfl, hXR_act_eq]
    rw [hlim_eq] at hsq
    refine hsq.congr' ?_
    filter_upwards [hsmall] with ε hε
    rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, show ((2 : ℕ) : ℝ) = 2 by rfl, hXε_act_eq ε hε]
  exact ⟨hwt_L1, hcur_L1, hact_tend⟩

end SmoothingHelpers

section MainTheorem

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Phase" => WithLp 2 (V × V)
local notation "Z" => ℝ × P

private theorem galilean_conv_eq_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : P → ℝ) (ε t : ℝ) (z : P) (g : P → E) :
    ((fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g) z =
      ∫ y : P, scaledPhaseKernel θ ε (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • g y := by
  rw [convolution_lsmul, ← integral_sub_left_eq_self
    (fun y : P => scaledPhaseKernel θ ε (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • g y) volume z]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  simp [sub_sub_cancel]

private theorem galilean_density_props
    {T : ℝ} (hT : 0 ≤ T) {R : ℝ}
    {θ : P → ℝ} (hθ_sm : ContDiff ℝ ∞ θ) (hcθ : HasCompactSupport θ)
    (hθ0 : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1) (hθeven : ∀ z, θ (-z) = θ z)
    (hθsupp : ∀ z ∈ Function.support θ, ‖z‖ ≤ 1)
    (νR : C(Icc 0 T, ProbabilityMeasure P)) (ρR : Z → ℝ)
    (hρR_m : Measurable ρR) (hρR_nn : ∀ p, 0 ≤ ρR p)
    (hρR_supp : ∀ p, p.2 ∉ Metric.closedBall (0 : P) R → ρR p = 0)
    (hνR_vol : ∀ t : Icc 0 T,
      (νR t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρR (t.1, z)))) :
    let R₁ : ℝ := R + T + 1
    let ρ_ε : ℝ → Z → ℝ := fun ε p =>
      ∫ y, scaledPhaseKernel θ ε (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2)
        ∂probabilityCurveKernel hT νR p.1
    ∀ ε ∈ Ioc (0 : ℝ) 1,
      (∀ t : ℝ, Integrable (fun y : P => ρR ((projIcc 0 T hT t).1, y)) volume) ∧
      (∀ t z, ρ_ε ε (t, z) =
        ((fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => ρR ((projIcc 0 T hT t).1, w))) z) ∧
      (∀ (t : Icc 0 T) (z : P), ρ_ε ε (t.1, z) =
        ((fun y : P => scaledPhaseKernel θ ε (y.1 - t.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => ρR (t.1, w))) z) ∧
      Continuous (ρ_ε ε) ∧
      (∀ t : ℝ, ContDiff ℝ ∞ (fun z : P => ρ_ε ε (t, z))) ∧
      (∀ p : Z, 0 ≤ ρ_ε ε p) ∧
      (∀ t : ℝ, (∫ z : P, ρ_ε ε (t, z)) = 1) ∧
      (∀ t ∈ Icc 0 T, ∀ z ∉ Metric.closedBall (0 : P) R₁, ρ_ε ε (t, z) = 0) := by
  dsimp only
  let R₁ : ℝ := R + T + 1
  let ρ_ε : ℝ → Z → ℝ := fun ε p =>
    ∫ y, scaledPhaseKernel θ ε (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2)
      ∂probabilityCurveKernel hT νR p.1
  intro ε hε
  have hsc_sm : ContDiff ℝ ∞ (scaledPhaseKernel θ ε) := by
    change ContDiff ℝ ∞ (fun z : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • z))
    exact contDiff_const.mul (hθ_sm.comp ((contDiff_const (c := ε⁻¹)).smul contDiff_id))
  have hsc_supp : HasCompactSupport (scaledPhaseKernel θ ε) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) 1) fun z hz => by
      rcases support_scaledPhaseKernel_subset hε.1.ne' hz with ⟨w, hw, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hε.1.le]
      calc
        ε * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hε.2 (norm_nonneg w)
        _ = ‖w‖ := one_mul _
        _ ≤ 1 := hθsupp w hw
  have h_proj_int (t : ℝ) : Integrable (fun y : P => ρR ((projIcc 0 T hT t).1, y)) volume := by
    let s := projIcc 0 T hT t
    exact integrable_of_lintegral_ofReal_lt_top
      (hρR_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => hρR_nn (s.1, y)) (by
        rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hνR_vol s]
        exact measure_lt_top _ _)
  have h_proj_mass (t : ℝ) : (∫ y : P, ρR ((projIcc 0 T hT t).1, y)) = 1 := by
    let s := projIcc 0 T hT t
    have h1 := congrArg (fun m : Measure P => (m univ).toReal) (hνR_vol s)
    rw [measure_univ, ENNReal.toReal_one, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (h_proj_int t)
        (Eventually.of_forall fun y => hρR_nn (s.1, y)),
      ENNReal.toReal_ofReal (integral_nonneg fun y => hρR_nn (s.1, y))] at h1
    exact h1.symm
  have hρ_ε_conv_all (t : ℝ) (z : P) :
      ρ_ε ε (t, z) =
        ((fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => ρR ((projIcc 0 T hT t).1, w))) z := by
    let s := projIcc 0 T hT t
    dsimp only [ρ_ε]
    change (∫ y : P, scaledPhaseKernel θ ε (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2)
      ∂(νR s : Measure P)) = _
    rw [hνR_vol s]
    have haems : AEMeasurable (fun w : P => ENNReal.ofReal (ρR (s.1, w))) volume :=
      (hρR_m.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.aemeasurable
    rw [integral_withDensity_eq_integral_toReal_smul₀ haems
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), galilean_conv_eq_integral]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hρR_nn (s.1, y)), smul_eq_mul, mul_comm, smul_eq_mul]
  have hρ_ε_conv_icc (t : Icc 0 T) (z : P) :
      ρ_ε ε (t.1, z) =
        ((fun y : P => scaledPhaseKernel θ ε (y.1 - t.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => ρR (t.1, w))) z := by
    have hs : projIcc 0 T hT t.1 = t := by ext; simp [projIcc_of_mem hT t.2]
    simpa only [hs] using hρ_ε_conv_all t.1 z
  have hρ_ε_cont : Continuous (ρ_ε ε) :=
    continuous_galilean_kernel_probabilityCurve hT νR hsc_sm hsc_supp
  have hρ_ε_sm (t : ℝ) : ContDiff ℝ ∞ (fun z : P => ρ_ε ε (t, z)) := by
    let s := projIcc 0 T hT t
    exact contDiff_galilean_kernel_integral_of_density (νR s : Measure P) (h_proj_int t)
      (Eventually.of_forall fun y => hρR_nn (s.1, y)) (hνR_vol s) hsc_sm hsc_supp t
  have hρ_ε_nn (p : Z) : 0 ≤ ρ_ε ε p := by
    rcases p with ⟨t, z⟩
    rw [hρ_ε_conv_all t z]
    exact integral_nonneg fun y => smul_nonneg (scaledPhaseKernel_nonneg hθ0 hε.1 _) (hρR_nn _)
  have hρ_ε_mass_t (t : ℝ) : (∫ z : P, ρ_ε ε (t, z)) = 1 := by
    let kt : P → ℝ := fun y => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)
    have heq_s : kt = fun y => scaledPhaseKernel θ ε ((galileanShear (-t)) y) := by
      ext y; simp [kt, galileanShear, neg_smul, sub_eq_add_neg]
    have hkt_i : Integrable kt volume := by
      rw [heq_s]
      exact (measurePreserving_galileanShear (d := d) (-t)).integrable_comp_of_integrable
        (integrable_scaledPhaseKernel (hθ_sm.continuous.integrable_of_hasCompactSupport hcθ) hε.1)
    have hkt_mass : (∫ y : P, kt y) = 1 := by
      rw [heq_s]
      have hmp := (measurePreserving_galileanShear (d := d) (-t)).integral_comp
        (galileanShear (-t)).toMeasurableEquiv.measurableEmbedding (scaledPhaseKernel θ ε)
      exact hmp.trans (integral_scaledPhaseKernel hmass hε.1)
    have heq : (fun z : P => ρ_ε ε (t, z)) = kt ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => ρR ((projIcc 0 T hT t).1, w)) := funext (hρ_ε_conv_all t)
    rw [heq, integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hkt_i (h_proj_int t),
      hkt_mass, h_proj_mass t]
    simp
  have hρ_ε_supp (t : ℝ) (ht : t ∈ Icc 0 T) (z : P) (hz : z ∉ Metric.closedBall (0 : P) R₁) :
      ρ_ε ε (t, z) = 0 := by
    have hk_p := scaledGalileanKernel_props hθ_sm hcθ hθ0 hmass hθeven hθsupp hT ht hε.1 hε.2
    rw [hρ_ε_conv_icc ⟨t, ht⟩ z, convolution_lsmul]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Function.support (fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2))
    · have hy_bnd := (hk_p.2.2.2.2.2.2.1 y hy).2.2.1
      have hzm : z - y ∉ Metric.closedBall (0 : P) R := by
        intro hm; apply hz
        rw [Metric.mem_closedBall, dist_zero_right] at hm ⊢
        calc
          ‖z‖ = ‖(z - y) + y‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ R + (1 + T) * ε := add_le_add hm hy_bnd
          _ ≤ R + (1 + T) * 1 := by gcongr; exact hε.2
          _ = R₁ := by dsimp [R₁]; ring
      dsimp only
      simp [hρR_supp (t, z - y) hzm]
    · simp [Function.notMem_support.mp hy]
  exact ⟨h_proj_int, hρ_ε_conv_all, hρ_ε_conv_icc, hρ_ε_cont, hρ_ε_sm, hρ_ε_nn,
    hρ_ε_mass_t, hρ_ε_supp⟩

theorem galilean_toProb_continuous
    {T R₁ : ℝ}
    {ρ_fn : Z → ℝ} (ν_fn : Icc 0 T → ProbabilityMeasure P)
    (hν_eq : ∀ t : Icc 0 T,
      (ν_fn t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρ_fn (t.1, z))))
    (h_cont : Continuous ρ_fn) (h_sm : ∀ t : ℝ, ContDiff ℝ ∞ (fun z : P => ρ_fn (t, z)))
    (h_nn : ∀ p : Z, 0 ≤ ρ_fn p)
    (h_supp : ∀ t ∈ Icc 0 T, ∀ z ∉ Metric.closedBall (0 : P) R₁, ρ_fn (t, z) = 0) :
    Continuous ν_fn := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  have h_eq (t : Icc 0 T) : (∫ z : P, f z ∂(ν_fn t : Measure P)) =
      ∫ z in Metric.closedBall (0 : P) R₁, ρ_fn (t.1, z) * f z := by
    rw [hν_eq t]
    have haems_t : AEMeasurable (fun z : P => ENNReal.ofReal (ρ_fn (t.1, z))) volume :=
      (h_sm t.1).continuous.measurable.ennreal_ofReal.aemeasurable
    rw [integral_withDensity_eq_integral_toReal_smul₀ haems_t
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine setIntegral_congr_ae (Metric.isClosed_closedBall.measurableSet)
        (Eventually.of_forall fun z _ => ?_)
      rw [ENNReal.toReal_ofReal (h_nn (t.1, z)), smul_eq_mul]
    · intro z hz
      rw [ENNReal.toReal_ofReal (h_nn (t.1, z)), smul_eq_mul, h_supp t.1 t.2 z hz, zero_mul]
  simp_rw [h_eq]
  obtain ⟨Mρ, hMρ⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : P) R₁)).bddAbove_image
    h_cont.norm.continuousOn
  let μB : Measure P := volume.restrict (Metric.closedBall (0 : P) R₁)
  have : IsFiniteMeasure μB :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall (0 : P) R₁).measure_lt_top⟩
  refine continuous_of_dominated (μ := μB)
    (F := fun t : Icc 0 T => fun z : P => ρ_fn (t.1, z) * f z)
    (bound := fun _ => max Mρ 0 * ‖f‖)
    (fun t => ((h_sm t.1).continuous.mul f.continuous).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun z => ?_)
    (integrable_const _)
    (Eventually.of_forall fun z => (h_cont.comp (continuous_subtype_val.prodMk continuous_const)).mul continuous_const)
  by_cases hz : z ∈ Metric.closedBall (0 : P) R₁
  · have hle : ‖ρ_fn (t.1, z)‖ ≤ Mρ := hMρ ⟨(t.1, z), ⟨t.2, hz⟩, rfl⟩
    rw [norm_mul]
    exact mul_le_mul (hle.trans (le_max_left _ _)) (f.norm_coe_le_norm z)
      (norm_nonneg _) (le_max_right _ _)
  · rw [h_supp t.1 t.2 z hz, zero_mul, norm_zero]
    exact mul_nonneg (le_max_right _ _) (norm_nonneg _)

private theorem galilean_curve_pde_and_action
    (T : ℝ) (hT : 0 ≤ T) (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (R : ℝ) (_hR : 0 ≤ R)
    (θ : P → ℝ) (hθ_sm : ContDiff ℝ ∞ θ) (hcθ : HasCompactSupport θ)
    (hθ0 : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1) (hθeven : ∀ z, θ (-z) = θ z)
    (hθsupp : ∀ z ∈ Function.support θ, ‖z‖ ≤ 1)
    (νR : C(Icc 0 T, ProbabilityMeasure P)) (ρR : Z → ℝ) (FR : Z → V)
    (hρR_m : Measurable ρR) (hFR_m : Measurable FR)
    (hρR_nn : ∀ p, 0 ≤ ρR p) (h_vac : ∀ p, ρR p = 0 → FR p = 0)
    (h_supp : ∀ p, p.2 ∉ Metric.closedBall (0 : P) R → ρR p = 0 ∧ FR p = 0)
    (hνR_vol : ∀ t : Icc 0 T,
      (νR t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρR (t.1, z))))
    (hPDE : HasWeakDivergenceZero
      ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun p => (ρR p, (ρR p • p.2.2, -(ρR p • gradient U p.2.1) + FR p))))
    (hact : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p)) < ⊤) :
    let R₁ : ℝ := R + T + 1
    let ρ_ε : ℝ → Z → ℝ := fun ε p =>
      ∫ y, scaledPhaseKernel θ ε (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2)
        ∂probabilityCurveKernel hT νR p.1
    let F_ε : ℝ → Z → V := fun ε p =>
      if p.1 ∈ Ioo 0 T then
        ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => FR (p.1, w))) p.2 +
          ρ_ε ε p • gradient U p.2.1 -
          ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
            (fun w => ρR (p.1, w) • gradient U w.1)) p.2
      else 0
    ∃ ν_ε : ∀ ε ∈ Ioc (0 : ℝ) 1, C(Icc 0 T, ProbabilityMeasure P),
      ∀ (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1),
        (∀ t : Icc 0 T, (ν_ε ε hε t : Measure P) =
          volume.withDensity (fun z => ENNReal.ofReal (ρ_ε ε (t.1, z)))) ∧
        (∀ p : Z, p.2 ∉ Metric.closedBall (0 : P) R₁ → F_ε ε p = 0) ∧
        (∀ p : Z, ρ_ε ε p = 0 → F_ε ε p = 0) ∧
        HasWeakDivergenceZero ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
          (fun p => (ρ_ε ε p, (ρ_ε ε p • p.2.2, -(ρ_ε ε p • gradient U p.2.1) + F_ε ε p))) ∧
        Integrable (F_ε ε) (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume) ∧
        (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F_ε ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε ε p)) < ⊤ := by
  dsimp only
  let R₁ : ℝ := R + T + 1
  let ρ_ε : ℝ → Z → ℝ := fun ε p =>
    ∫ y, scaledPhaseKernel θ ε (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2)
      ∂probabilityCurveKernel hT νR p.1
  let F_ε : ℝ → Z → V := fun ε p =>
    if p.1 ∈ Ioo 0 T then
      ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => FR (p.1, w))) p.2 +
        ρ_ε ε p • gradient U p.2.1 -
        ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => ρR (p.1, w) • gradient U w.1)) p.2
    else 0
  have hd (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) := galilean_density_props hT hθ_sm hcθ hθ0 hmass hθeven
    hθsupp νR ρR hρR_m hρR_nn (fun p hp => (h_supp p hp).1) hνR_vol ε hε
  let toProb : ∀ ε ∈ Ioc (0 : ℝ) 1, Icc 0 T → ProbabilityMeasure P := fun ε hε t =>
    ⟨volume.withDensity (fun z => ENNReal.ofReal (ρ_ε ε (t.1, z))),
      isProbabilityMeasure_withDensity_ofReal
        (Eventually.of_forall fun z => (hd ε hε).2.2.2.2.2.1 (t.1, z))
        ((hd ε hε).2.2.2.2.2.2.1 t.1)⟩
  let ν_ε : ∀ ε ∈ Ioc (0 : ℝ) 1, C(Icc 0 T, ProbabilityMeasure P) := fun ε hε =>
    { toFun := toProb ε hε
      continuous_toFun := galilean_toProb_continuous (toProb ε hε) (fun _ => rfl)
        (hd ε hε).2.2.2.1 (hd ε hε).2.2.2.2.1 (hd ε hε).2.2.2.2.2.1
        (hd ε hε).2.2.2.2.2.2.2 }
  refine ⟨ν_ε, fun ε hε => ?_⟩
  have hdp := hd ε hε
  obtain ⟨h_proj_int, _, hρ_ε_conv_icc, hρ_ε_cont, _, hρ_ε_nn, _, hρ_ε_supp⟩ := hdp
  have hF_ε_supp (p : Z) (hp : p.2 ∉ Metric.closedBall (0 : P) R₁) : F_ε ε p = 0 := by
    dsimp only [F_ε]
    split_ifs with ht
    · have ht_icc : p.1 ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
      have hk_p := scaledGalileanKernel_props hθ_sm hcθ hθ0 hmass hθeven hθsupp hT ht_icc hε.1 hε.2
      have h_unfold : ρ_ε ε p = (fun ε p =>
        ∫ y, scaledPhaseKernel θ ε (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2)
          ∂probabilityCurveKernel hT νR p.1) ε (p.1, p.2) := rfl
      rw [h_unfold, hρ_ε_supp p.1 ht_icc p.2 hp, zero_smul, add_zero]
      have hz_zero (y : P) (hy : y ∈ Function.support (fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2))) :
          p.2 - y ∉ Metric.closedBall (0 : P) R := by
        have hy_bnd := (hk_p.2.2.2.2.2.2.1 y hy).2.2.1
        intro hm; apply hp
        rw [Metric.mem_closedBall, dist_zero_right] at hm ⊢
        calc
          ‖p.2‖ = ‖(p.2 - y) + y‖ := by congr 1; abel
          _ ≤ ‖p.2 - y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ R + (1 + T) * ε := add_le_add hm hy_bnd
          _ ≤ R + (1 + T) * 1 := by gcongr; exact hε.2
          _ = R₁ := by dsimp [R₁]; ring
      have h1 : ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => FR (p.1, w))) p.2 = 0 := by
        rw [galilean_conv_eq_integral]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : p.2 - y ∈ Function.support (fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2))
        · have hy' : (fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) (p.2 - y) ≠ 0 := hy
          have hnot := hz_zero (p.2 - y) hy'
          rw [sub_sub_cancel] at hnot
          simp [(h_supp (p.1, y) hnot).2]
        · have h0 : scaledPhaseKernel θ ε (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2) = 0 := by
            simpa [Function.notMem_support] using hy
          simp [h0]
      have h3 : ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => ρR (p.1, w) • gradient U w.1)) p.2 = 0 := by
        rw [galilean_conv_eq_integral]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : p.2 - y ∈ Function.support (fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2))
        · have hnot := hz_zero (p.2 - y) hy
          rw [sub_sub_cancel] at hnot
          simp [(h_supp (p.1, y) hnot).1]
        · have h0 : scaledPhaseKernel θ ε (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2) = 0 := by
            simpa [Function.notMem_support] using hy
          simp [h0]
      rw [h1, h3, sub_zero]
    · rfl
  have h_vac_ε (p : Z) (hp0 : ρ_ε ε p = 0) : F_ε ε p = 0 := by
    dsimp only [F_ε]
    split_ifs with ht
    · have ht_icc : p.1 ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
      rw [hp0, zero_smul, add_zero]
      have hconv_zero : (∫ y : P, scaledPhaseKernel θ ε (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2) *
          ρR (p.1, y)) = 0 := by
        have heq := hρ_ε_conv_icc ⟨p.1, ht_icc⟩ p.2
        change ρ_ε ε p = _ at heq
        rw [hp0, galilean_conv_eq_integral] at heq
        simpa [smul_eq_mul] using heq.symm
      have hk_p := scaledGalileanKernel_props hθ_sm hcθ hθ0 hmass hθeven hθsupp hT ht_icc hε.1 hε.2
      have hk_cont : Continuous (fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) := hk_p.1.continuous
      have hk_supp : HasCompactSupport (fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) := hk_p.2.1
      have h_int_pos : Integrable (fun y : P =>
          scaledPhaseKernel θ ε (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2) * ρR (p.1, y)) volume := by
        let k_p : P → ℝ := fun u => scaledPhaseKernel θ ε (u.1 - p.1 • u.2, u.2)
        have hker : Continuous (fun y : P => k_p (p.2 - y)) :=
          hk_cont.comp (continuous_const.sub continuous_id)
        have hker_s : HasCompactSupport (fun y : P => k_p (p.2 - y)) :=
          hk_supp.comp_isClosedEmbedding
            ((show Function.LeftInverse (fun u : P => p.2 - u) (fun y : P => p.2 - y) from
              fun _ => by simp).isClosedEmbedding
              (continuous_const.sub continuous_id) (continuous_const.sub continuous_id))
        have h_bnd_ρ : Integrable (fun y => ρR (p.1, y)) volume := by
          simpa only [projIcc_of_mem hT ht_icc] using h_proj_int p.1
        obtain ⟨M, hM⟩ := hker_s.isCompact.bddAbove_image hker.norm.continuousOn
        have hint_kp : Integrable (fun y : P => k_p (p.2 - y) * ρR (p.1, y)) volume := by
          refine (h_bnd_ρ.norm.const_mul (max M 0)).mono'
            (hker.aestronglyMeasurable.mul
              (hρR_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
          filter_upwards with y
          by_cases hy : y ∈ tsupport (fun y : P => k_p (p.2 - y))
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_right ((hM (mem_image_of_mem _ hy)).trans (le_max_left _ _))
              (norm_nonneg _)
          · rw [image_eq_zero_of_notMem_tsupport hy, norm_mul, norm_zero, zero_mul]
            exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
        refine hint_kp.congr (Eventually.of_forall fun y => by
          dsimp only [k_p]
          congr 2)
      have hae_zero : ∀ᵐ y : P ∂volume,
          scaledPhaseKernel θ ε (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2) * ρR (p.1, y) = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun y => mul_nonneg (scaledPhaseKernel_nonneg hθ0 hε.1 _) (hρR_nn _))
          h_int_pos).mp hconv_zero
      have h1 : ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => FR (p.1, w))) p.2 = 0 := by
        rw [galilean_conv_eq_integral]
        by_cases hi : Integrable (fun y : P =>
            scaledPhaseKernel θ ε (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2) • FR (p.1, y)) volume
        · refine integral_eq_zero_of_ae ?_
          filter_upwards [hae_zero] with y hy
          rcases mul_eq_zero.mp hy with hk0 | hρ0
          · rw [hk0, zero_smul]; rfl
          · rw [h_vac (p.1, y) hρ0, smul_zero]; rfl
        · exact integral_undef hi
      have h3 : ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => ρR (p.1, w) • gradient U w.1)) p.2 = 0 := by
        rw [galilean_conv_eq_integral]
        by_cases hi : Integrable (fun y : P =>
            scaledPhaseKernel θ ε (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2) •
              (ρR (p.1, y) • gradient U y.1)) volume
        · refine integral_eq_zero_of_ae ?_
          filter_upwards [hae_zero] with y hy
          rcases mul_eq_zero.mp hy with hk0 | hρ0
          · rw [hk0, zero_smul]; rfl
          · rw [hρ0, zero_smul, smul_zero]; rfl
        · exact integral_undef hi
      rw [h1, h3, sub_zero]
    · rfl
  let ν_t : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_st : Measure Z := ν_t.prod volume
  have h_st_eq : (volume : Measure Z).restrict (Ioo 0 T ×ˢ (univ : Set P)) = μ_st := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hρR_st_i : Integrable ρR μ_st := by
    have hocc_wd : occupationMeasure hT νR = μ_st.withDensity (fun p => ENNReal.ofReal (ρR p)) :=
      occupationMeasure_eq_withDensity_prod_of_aemeasurable hT νR volume hρR_m.aemeasurable hνR_vol
    refine integrable_of_lintegral_ofReal_lt_top hρR_m.aestronglyMeasurable
      (Eventually.of_forall hρR_nn) ?_
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hocc_wd]
    exact measure_lt_top _ _
  have hact_st : (∫⁻ p, (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p) ∂μ_st) < ⊤ := by
    rwa [← h_st_eq]
  have hFR_st_i : Integrable FR μ_st :=
    integrable_field_of_real_action hρR_st_i (Eventually.of_forall hρR_nn)
      hFR_m.aestronglyMeasurable hact_st.ne
  have hρG_st_i : Integrable (fun p : Z => ρR p • gradient U p.2.1) μ_st := by
    obtain ⟨MU, hMU⟩ := (isCompact_closedBall (0 : P) R).bddAbove_image
      ((contDiff_gradient_of_smooth hU).continuous.comp continuous_fst).norm.continuousOn
    refine (hρR_st_i.norm.const_mul (max MU 0)).mono'
      (hρR_m.aestronglyMeasurable.smul
        ((contDiff_gradient_of_smooth hU).continuous.comp (continuous_fst.comp continuous_snd)).aestronglyMeasurable)
      ?_
    filter_upwards with p
    by_cases hp : p.2 ∈ Metric.closedBall (0 : P) R
    · rw [norm_smul, Real.norm_of_nonneg (hρR_nn p), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hMU (mem_image_of_mem _ hp)).trans (le_max_left _ _))
        (hρR_nn p)
    · rw [(h_supp p hp).1, zero_smul, norm_zero]
      simp
  have hk_int : Integrable (scaledPhaseKernel θ ε) volume :=
    integrable_scaledPhaseKernel (hθ_sm.continuous.integrable_of_hasCompactSupport hcθ) hε.1
  have hPDE' : HasWeakDivergenceZero
      ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun p => (ρR p, (ρR p • p.2.2, FR p - ρR p • gradient U p.2.1))) :=
    hPDE.congr_ae (Eventually.of_forall fun p => by simp only [Prod.mk.injEq, true_and]; abel)
  have hsc_cont : Continuous (scaledPhaseKernel θ ε) :=
    (contDiff_const.mul (hθ_sm.comp ((contDiff_const (c := ε⁻¹)).smul contDiff_id))).continuous
  have hsc_supp : HasCompactSupport (scaledPhaseKernel θ ε) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) 1) fun z hz => by
      rcases support_scaledPhaseKernel_subset hε.1.ne' hz with ⟨w, hw, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hε.1.le]
      calc
        ε * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hε.2 (norm_nonneg w)
        _ = ‖w‖ := one_mul _
        _ ≤ 1 := hθsupp w hw
  have hPDE_conv := hasWeakDivergenceZero_galilean_force_convolution
    (contDiff_gradient_of_smooth hU).continuous hρR_st_i hFR_st_i hPDE' hsc_cont hsc_supp
  have hρ_conv_ae : ∀ᵐ p : Z ∂μ_st, ρ_ε ε p =
      ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => ρR (p.1, w))) p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
      with p hp
    exact hρ_ε_conv_icc ⟨p.1, hp.1.le, hp.2.le⟩ p.2
  have hPDE_ε : HasWeakDivergenceZero ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun p => (ρ_ε ε p, (ρ_ε ε p • p.2.2, -(ρ_ε ε p • gradient U p.2.1) + F_ε ε p))) := by
    refine hPDE_conv.congr_ae ?_
    change _ =ᵐ[volume.restrict (Ioo 0 T ×ˢ (univ : Set P))] _
    rw [h_st_eq]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
      with p hp
    have hρ_p := hρ_ε_conv_icc ⟨p.1, hp.1.le, hp.2.le⟩ p.2
    have hF_p : F_ε ε p =
        ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => FR (p.1, w))) p.2 +
          ρ_ε ε p • gradient U p.2.1 -
          ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
            (fun w => ρR (p.1, w) • gradient U w.1)) p.2 := by
      dsimp only [F_ε]; simp only [hp, ↓reduceIte]
    rw [← hρ_p, ← hF_p]
    congr 1; congr 1; abel
  have hC_i : Integrable (fun p : Z =>
      ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => FR (p.1, w))) p.2) μ_st :=
    integrable_galilean_convolution hk_int hFR_st_i
  have hρ_ε_i : Integrable (ρ_ε ε) μ_st :=
    (integrable_galilean_convolution hk_int hρR_st_i).congr (EventuallyEq.symm hρ_conv_ae)
  have hρG_ε_i : Integrable (fun p : Z => ρ_ε ε p • gradient U p.2.1) μ_st := by
    obtain ⟨MU1, hMU1⟩ := (isCompact_closedBall (0 : P) R₁).bddAbove_image
      ((contDiff_gradient_of_smooth hU).continuous.comp continuous_fst).norm.continuousOn
    refine (hρ_ε_i.norm.const_mul (max MU1 0)).mono'
      ((hρ_ε_cont.aestronglyMeasurable).smul
        ((contDiff_gradient_of_smooth hU).continuous.comp (continuous_fst.comp continuous_snd)).aestronglyMeasurable)
      ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
      with p hp
    by_cases hmem : p.2 ∈ Metric.closedBall (0 : P) R₁
    · rw [norm_smul, Real.norm_of_nonneg (hρ_ε_nn p), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hMU1 (mem_image_of_mem _ hmem)).trans (le_max_left _ _))
        (hρ_ε_nn p)
    · have h_unfold : ρ_ε ε p = (fun ε p =>
        ∫ y, scaledPhaseKernel θ ε (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2)
          ∂probabilityCurveKernel hT νR p.1) ε (p.1, p.2) := rfl
      rw [h_unfold, hρ_ε_supp p.1 ⟨hp.1.le, hp.2.le⟩ p.2 hmem, zero_smul, norm_zero]
      simp
  have hG_conv_i : Integrable (fun p : Z =>
      ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => ρR (p.1, w) • gradient U w.1)) p.2) μ_st :=
    integrable_galilean_convolution hk_int hρG_st_i
  have hF_ε_i : Integrable (F_ε ε) μ_st := by
    refine ((hC_i.add hρG_ε_i).sub hG_conv_i).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
      with p hp
    dsimp only [F_ε]
    simp only [hp, ↓reduceIte]
    rfl
  have hC_act : (∫⁻ p : Z,
      quadraticAction (ρ_ε ε p).toNNReal
        (((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => FR (p.1, w))) p.2) ∂μ_st) ≤
      ∫⁻ p : Z, quadraticAction (ρR p).toNNReal (FR p) ∂μ_st := by
    have hsub := lintegral_action_galilean_convolution_le hk_int
      (Eventually.of_forall (scaledPhaseKernel_nonneg hθ0 hε.1))
      (integral_scaledPhaseKernel hmass hε.1) hρR_st_i (Eventually.of_forall hρR_nn) hFR_st_i
    refine (lintegral_congr_ae ?_).trans_le hsub
    filter_upwards [hρ_conv_ae] with p hp
    rw [hp]
  have hE_l2 := exists_galilean_force_error_l2_bound ((contDiff_gradient_of_smooth hU).of_le (by simp))
    hθ_sm.continuous hcθ hθ0 hmass (isCompact_closedBall (0 : P) R₁) hT
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht => ⟨ht.1.le, ht.2.le⟩)
    hρR_st_i (Eventually.of_forall hρR_nn)
  obtain ⟨CF, _hCF, hE_bnd⟩ := hE_l2
  have hE_fin : (∫⁻ p : Z, quadraticAction (ρ_ε ε p).toNNReal
      (ρ_ε ε p • gradient U p.2.1 -
        ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => ρR (p.1, w) • gradient U w.1)) p.2) ∂μ_st) < ⊤ := by
    let Q_R : Set P := Metric.closedBall (0 : P) R₁
    let μQ : Measure Z := μ_st.restrict (Prod.snd ⁻¹' Q_R)
    let E_err : Z → V := galileanForceError (scaledPhaseKernel θ ε) ρR (gradient U)
    have hE_norm := (hE_bnd ε hε.1 hε.2).1
    have he_rpow : (∫⁻ p, ENNReal.ofReal (‖(Real.sqrt (ρ_ε ε p))⁻¹ • E_err p‖ ^ 2) ∂μQ) < ⊤ := by
      have h_ae_eq : ∀ᵐ p : Z ∂μQ,
          ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
            (fun w => ρR (p.1, w))) p.2 = ρ_ε ε p :=
        ae_mono Measure.restrict_le_self (EventuallyEq.symm hρ_conv_ae)
      have h_conv_m : AEStronglyMeasurable (fun p : Z => E_err p) μ_st := by
        refine (hρG_ε_i.sub hG_conv_i).aestronglyMeasurable.congr ?_
        filter_upwards [hρ_conv_ae] with p hp
        dsimp only [E_err, galileanForceError, Pi.sub_apply]; rw [hp]
      have hm_lhs : AEStronglyMeasurable (fun p : Z => (Real.sqrt (ρ_ε ε p))⁻¹ • E_err p) μQ :=
        ((hρ_ε_cont.aestronglyMeasurable.aemeasurable.sqrt.inv.aestronglyMeasurable).mono_measure
          Measure.restrict_le_self).smul (h_conv_m.mono_measure Measure.restrict_le_self)
      have he_l2' : eLpNorm (fun p : Z => (Real.sqrt (ρ_ε ε p))⁻¹ • E_err p) 2 μQ < ⊤ := by
        refine (eLpNorm_congr_ae ?_).trans_lt hE_norm
        filter_upwards [h_ae_eq] with p hp
        rw [hp]
      rw [eLpNorm_two_eq_lintegral_norm_sq_rpow hm_lhs] at he_l2'
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp he_l2'
    have hC_vac : ∀ᵐ p : Z ∂μ_st, ρ_ε ε p = 0 →
        ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => FR (p.1, w))) p.2 = 0 :=
      ae_zero_of_real_action_ne_top hρ_ε_cont.aestronglyMeasurable.aemeasurable
        (Eventually.of_forall hρ_ε_nn) hC_i.aestronglyMeasurable (hC_act.trans_lt hact_st).ne
    have h_vac_E : ∀ᵐ p : Z ∂μ_st, ρ_ε ε p = 0 → E_err p = 0 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo), hC_vac]
        with p hp hC0 hp0
      have heq_f : F_ε ε p =
          ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
            (fun w => FR (p.1, w))) p.2 + E_err p := by
        dsimp only [F_ε, E_err, galileanForceError]
        simp only [hp, ↓reduceIte]
        have hconv_p : ρ_ε ε p =
            ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
              (fun w => ρR (p.1, w))) p.2 :=
          hρ_ε_conv_icc ⟨p.1, hp.1.le, hp.2.le⟩ p.2
        rw [← hconv_p]
        abel
      have hF0 := h_vac_ε p hp0
      rw [hF0, hC0 hp0, zero_add] at heq_f
      exact heq_f.symm
    have hE_supp : ∀ᵐ p : Z ∂μ_st, p.2 ∉ Q_R → E_err p = 0 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
        with p hp hnot
      have hp_icc : p.1 ∈ Icc 0 T := ⟨hp.1.le, hp.2.le⟩
      have hk_p := scaledGalileanKernel_props hθ_sm hcθ hθ0 hmass hθeven hθsupp hT hp_icc hε.1 hε.2
      have h1 : ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => ρR (p.1, w))) p.2 = 0 := by
        rw [← hρ_ε_conv_icc ⟨p.1, hp_icc⟩ p.2]
        exact hρ_ε_supp p.1 hp_icc p.2 hnot
      have h3 : ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => ρR (p.1, w) • gradient U w.1)) p.2 = 0 := by
        rw [galilean_conv_eq_integral]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : p.2 - y ∈ Function.support (fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2))
        · have hy_bnd := (hk_p.2.2.2.2.2.2.1 (p.2 - y) hy).2.2.1
          have hzm : y ∉ Metric.closedBall (0 : P) R := by
            intro hm; apply hnot
            rw [Metric.mem_closedBall, dist_zero_right] at hm ⊢
            calc
              ‖p.2‖ = ‖y + (p.2 - y)‖ := by congr 1; abel
              _ ≤ ‖y‖ + ‖p.2 - y‖ := norm_add_le _ _
              _ ≤ R + (1 + T) * ε := add_le_add hm hy_bnd
              _ ≤ R + (1 + T) * 1 := by gcongr; exact hε.2
              _ = R₁ := by dsimp [R₁]; ring
          dsimp only
          rw [(h_supp (p.1, y) hzm).1, zero_smul, smul_zero]; rfl
        · have h0 : scaledPhaseKernel θ ε (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2) = 0 := by
            simpa [Function.notMem_support] using hy
          dsimp only
          rw [h0, zero_smul]; rfl
      dsimp only [E_err, galileanForceError]
      rw [h1, zero_smul, h3, sub_zero]
    have h_eq_E : (∫⁻ p : Z, quadraticAction (ρ_ε ε p).toNNReal
        (ρ_ε ε p • gradient U p.2.1 -
          ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
            (fun w => ρR (p.1, w) • gradient U w.1)) p.2) ∂μ_st) =
        ∫⁻ p : Z, ENNReal.ofReal (‖(Real.sqrt (ρ_ε ε p))⁻¹ • E_err p‖ ^ 2) ∂μQ := by
      have heq1 : (∫⁻ p : Z, quadraticAction (ρ_ε ε p).toNNReal
          (ρ_ε ε p • gradient U p.2.1 -
            ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
              (fun w => ρR (p.1, w) • gradient U w.1)) p.2) ∂μ_st) =
          ∫⁻ p : Z, quadraticAction (ρ_ε ε p).toNNReal (E_err p) ∂μ_st := by
        refine lintegral_congr_ae ?_
        filter_upwards [hρ_conv_ae] with p hp
        dsimp only [E_err, galileanForceError]; rw [hp]
      rw [heq1, lintegral_real_action_eq_lintegral_norm_sq (Eventually.of_forall hρ_ε_nn) h_vac_E]
      have hm_Q : MeasurableSet (Prod.snd ⁻¹' Q_R : Set Z) :=
        measurable_snd (Metric.isClosed_closedBall.measurableSet)
      rw [← lintegral_indicator hm_Q]
      refine lintegral_congr_ae ?_
      filter_upwards [hE_supp] with p hp
      by_cases hmem : p ∈ Prod.snd ⁻¹' Q_R
      · rw [indicator_of_mem hmem]
      · have hnot : p.2 ∉ Q_R := hmem
        rw [indicator_of_notMem hmem, hp hnot, smul_zero, norm_zero, sq_eq_zero_iff.mpr rfl,
          ENNReal.ofReal_zero]
    rw [h_eq_E]
    exact he_rpow
  have hact_ε_fin : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖F_ε ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε ε p)) < ⊤ := by
    rw [h_st_eq]
    have hquad_add (r : ℝ) (_hr : 0 ≤ r) (a b : V) :
        quadraticAction r.toNNReal (a + b) ≤
          2 * quadraticAction r.toNNReal a + 2 * quadraticAction r.toNNReal b := by
      have hnorm_sq : ENNReal.ofReal (‖a + b‖ ^ 2) ≤
          2 * ENNReal.ofReal (‖a‖ ^ 2) + 2 * ENNReal.ofReal (‖b‖ ^ 2) := by
        have hr_sq : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
          have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
          have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
        calc
          ENNReal.ofReal (‖a + b‖ ^ 2) ≤ ENNReal.ofReal (2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2) :=
            ENNReal.ofReal_le_ofReal hr_sq
          _ = 2 * ENNReal.ofReal (‖a‖ ^ 2) + 2 * ENNReal.ofReal (‖b‖ ^ 2) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
            norm_num
      have h_nnsq (v : V) : (‖v‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
        change (‖v‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((‖v‖₊ : ℝ) ^ 2)
        rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
      change (‖a + b‖₊ : ℝ≥0∞) ^ 2 / (r.toNNReal : ℝ≥0∞) ≤
        2 * ((‖a‖₊ : ℝ≥0∞) ^ 2 / (r.toNNReal : ℝ≥0∞)) +
          2 * ((‖b‖₊ : ℝ≥0∞) ^ 2 / (r.toNNReal : ℝ≥0∞))
      simp_rw [h_nnsq, ← mul_div_assoc, ← ENNReal.add_div]
      exact ENNReal.div_le_div_right hnorm_sq _
    have hpw : ∀ᵐ p : Z ∂μ_st,
        (‖F_ε ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε ε p) ≤
          2 * quadraticAction (ρ_ε ε p).toNNReal
            (((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
              (fun w => FR (p.1, w))) p.2) +
          2 * quadraticAction (ρ_ε ε p).toNNReal
            (ρ_ε ε p • gradient U p.2.1 -
              ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
                (fun w => ρR (p.1, w) • gradient U w.1)) p.2) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
        with p hp
      have hF_p : F_ε ε p =
          ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
            (fun w => FR (p.1, w))) p.2 +
          (ρ_ε ε p • gradient U p.2.1 -
            ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
              (fun w => ρR (p.1, w) • gradient U w.1)) p.2) := by
        dsimp only [F_ε]; simp only [hp, ↓reduceIte]; abel
      change quadraticAction (ρ_ε ε p).toNNReal (F_ε ε p) ≤ _
      rw [hF_p]
      exact hquad_add (ρ_ε ε p) (hρ_ε_nn p) _ _
    have hm_C : AEMeasurable (fun p : Z => quadraticAction (ρ_ε ε p).toNNReal
        (((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => FR (p.1, w))) p.2)) μ_st :=
      aemeasurable_quadraticAction
        (hρ_ε_cont.aestronglyMeasurable.aemeasurable.real_toNNReal) hC_i.aestronglyMeasurable
    have hm_E : AEMeasurable (fun p : Z => quadraticAction (ρ_ε ε p).toNNReal
        (ρ_ε ε p • gradient U p.2.1 -
          ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
            (fun w => ρR (p.1, w) • gradient U w.1)) p.2)) μ_st :=
      aemeasurable_quadraticAction
        (hρ_ε_cont.aestronglyMeasurable.aemeasurable.real_toNNReal)
        (hρG_ε_i.sub hG_conv_i).aestronglyMeasurable
    refine (lintegral_mono_ae hpw).trans_lt ?_
    rw [lintegral_add_left' (hm_C.const_mul 2), lintegral_const_mul'' 2 hm_C,
      lintegral_const_mul'' 2 hm_E]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) (hC_act.trans_lt hact_st),
      ENNReal.mul_lt_top (by norm_num) hE_fin⟩
  exact ⟨fun _ => rfl, hF_ε_supp, h_vac_ε, hPDE_ε, hF_ε_i, hact_ε_fin⟩

private theorem galilean_w2_bound
    {T : ℝ} (hT : 0 ≤ T) {θ : P → ℝ} (hθ_sm : ContDiff ℝ ∞ θ)
    (hcθ : HasCompactSupport θ) (hθ0 : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1)
    (hθeven : ∀ z, θ (-z) = θ z) (hθsupp : ∀ z ∈ Function.support θ, ‖z‖ ≤ 1)
    (νR : ProbabilityMeasure P) (rR : P → ℝ) (hrR_m : Measurable rR)
    (hrR_nn : ∀ z, 0 ≤ rR z) (hrR_int : Integrable rR volume)
    (hνR_vol : (νR : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (rR z)))
    (r_ε : P → ℝ) (hr_ε_nn : ∀ z, 0 ≤ r_ε z) (hr_ε_mass : (∫ z : P, r_ε z) = 1)
    {t ε : ℝ} (ht : t ∈ Icc 0 T) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hconv : ∀ z : P, r_ε z =
      ((fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] rR) z) :
    let ν_ε : ProbabilityMeasure P :=
      ⟨volume.withDensity (fun z => ENNReal.ofReal (r_ε z)),
        isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall hr_ε_nn) hr_ε_mass⟩
    wasserstein 2 (ν_ε.map (WithLp.toLp 2)) (νR.map (WithLp.toLp 2)) ≤
      ENNReal.ofReal (Real.sqrt ((1 + T) ^ 2 + 1) * ε) := by
  let ν_ε : ProbabilityMeasure P :=
    ⟨volume.withDensity (fun z => ENNReal.ofReal (r_ε z)),
      isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall hr_ε_nn) hr_ε_mass⟩
  have hk_p := scaledGalileanKernel_props hθ_sm hcθ hθ0 hmass hθeven hθsupp hT ht hε.1 hε.2
  let k : P → ℝ := fun y => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)
  obtain ⟨hk_sm, hk_supp, hk_nn, hk_mass, _hk_even, _hk_cent, hk_bnd, _⟩ := hk_p
  let κ_P : ProbabilityMeasure P :=
    ⟨volume.withDensity (fun u => ENNReal.ofReal (k u)),
      isProbabilityMeasure_withDensity_ofReal (Eventually.of_forall hk_nn) hk_mass⟩
  let toLp : P → Phase := WithLp.toLp 2
  have h_toLp_c : Continuous toLp :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.continuous
  have h_toLp_m : Measurable toLp := h_toLp_c.measurable
  let κ : ProbabilityMeasure Phase := κ_P.map toLp
  have hκ_supp : ∀ᵐ u ∂(κ : Measure Phase), ‖u‖ ≤ Real.sqrt ((1 + T) ^ 2 + 1) * ε := by
    dsimp only [κ]
    rw [ProbabilityMeasure.toMeasure_map,
      ae_map_iff h_toLp_m.aemeasurable
        (measurableSet_le continuous_norm.measurable measurable_const)]
    change ∀ᵐ y ∂volume.withDensity (fun u => ENNReal.ofReal (k u)),
      ‖toLp y‖ ≤ Real.sqrt ((1 + T) ^ 2 + 1) * ε
    rw [ae_withDensity_iff' hk_sm.continuous.measurable.ennreal_ofReal.aemeasurable]
    refine Eventually.of_forall fun y hy => ?_
    have hmem : y ∈ Function.support k := fun h0 => hy (by
      change ENNReal.ofReal (k y) = 0
      rw [h0, ENNReal.ofReal_zero])
    exact (hk_bnd y hmem).2.2.2
  have h_P_eq : ((νR.prod κ_P).map (fun p : P × P => p.1 + p.2)) = ν_ε := by
    apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    have hsum_m : Measurable (fun p : P × P => p.1 + p.2) := measurable_fst.add measurable_snd
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hsum_m hs,
      ProbabilityMeasure.toMeasure_prod, ← lintegral_indicator_one (hs.preimage hsum_m),
      lintegral_prod _ (measurable_one.indicator (hs.preimage hsum_m)).aemeasurable]
    have h_inner (y : P) :
        (∫⁻ u : P, ((fun q : P × P => q.1 + q.2) ⁻¹' s).indicator 1 (y, u)
          ∂(κ_P : Measure P)) =
        ∫⁻ z : P, s.indicator (fun _ => (1 : ℝ≥0∞)) z * ENNReal.ofReal (k (z - y)) := by
      have hk_m : Measurable (fun u : P => ENNReal.ofReal (k u)) :=
        hk_sm.continuous.measurable.ennreal_ofReal
      have hg : Measurable (fun u : P => s.indicator (fun _ => (1 : ℝ≥0∞)) (y + u)) :=
        (measurable_const.indicator hs).comp (measurable_const.add measurable_id)
      change (∫⁻ u : P, s.indicator (fun _ => (1 : ℝ≥0∞)) (y + u)
        ∂volume.withDensity (fun u => ENNReal.ofReal (k u))) = _
      rw [lintegral_withDensity_eq_lintegral_mul volume hk_m hg,
        ← lintegral_add_left_eq_self (fun z : P => s.indicator (fun _ => (1 : ℝ≥0∞)) z *
          ENNReal.ofReal (k (z - y))) y]
      refine lintegral_congr fun u => ?_
      dsimp only [Pi.mul_apply]
      rw [add_sub_cancel_left, mul_comm]
    simp_rw [h_inner]
    rw [hνR_vol, lintegral_withDensity_eq_lintegral_mul volume hrR_m.ennreal_ofReal ?_]
    swap
    · exact (((measurable_const.indicator hs).comp measurable_snd).mul
        ((hk_sm.continuous.measurable.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal)).lintegral_prod_right'
    have heq_mul : (∫⁻ y : P, ENNReal.ofReal (rR y) *
        ∫⁻ z : P, s.indicator (fun _ => (1 : ℝ≥0∞)) z * ENNReal.ofReal (k (z - y))) =
        ∫⁻ y : P, ∫⁻ z : P, s.indicator (fun _ => (1 : ℝ≥0∞)) z *
          (ENNReal.ofReal (k (z - y)) * ENNReal.ofReal (rR y)) := by
      refine lintegral_congr fun y => ?_
      have h_meas_z : Measurable (fun z : P =>
          s.indicator (fun _ => (1 : ℝ≥0∞)) z * ENNReal.ofReal (k (z - y))) :=
        (measurable_const.indicator hs).mul
          ((hk_sm.continuous.measurable.comp (measurable_id.sub measurable_const)).ennreal_ofReal)
      rw [← lintegral_const_mul _ h_meas_z]
      refine lintegral_congr fun z => by ring
    simp_rw [Pi.mul_apply]
    rw [heq_mul, lintegral_lintegral_swap]
    · have heq_z (z : P) : (∫⁻ y : P, s.indicator (fun _ => (1 : ℝ≥0∞)) z *
          (ENNReal.ofReal (k (z - y)) * ENNReal.ofReal (rR y))) =
          s.indicator (fun _ => (1 : ℝ≥0∞)) z * ENNReal.ofReal (r_ε z) := by
        have heq_y (y : P) : ENNReal.ofReal (k (z - y)) * ENNReal.ofReal (rR y) =
            ENNReal.ofReal (k (z - y) * rR y) := (ENNReal.ofReal_mul (hk_nn (z - y))).symm
        simp_rw [heq_y]
        have hkr_m : Measurable (fun y : P => ENNReal.ofReal (k (z - y) * rR y)) :=
          ((hk_sm.continuous.measurable.comp (measurable_const.sub measurable_id)).mul hrR_m).ennreal_ofReal
        rw [lintegral_const_mul _ hkr_m]
        have hconv_z : r_ε z = ∫ y : P, k (z - y) * rR y := by
          rw [hconv z, galilean_conv_eq_integral]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simp [k, smul_eq_mul, sub_eq_add_neg, smul_add, smul_neg]
        have h_pos_y (y : P) : 0 ≤ k (z - y) * rR y := mul_nonneg (hk_nn _) (hrR_nn _)
        have h_int_y : Integrable (fun y => k (z - y) * rR y) volume := by
          have hkt : Continuous (fun y => k (z - y)) :=
            hk_sm.continuous.comp (continuous_const.sub continuous_id)
          have hks : HasCompactSupport (fun y => k (z - y)) :=
            hk_supp.comp_isClosedEmbedding
              ((show Function.LeftInverse (fun u : P => z - u) (fun y : P => z - y) from
                fun _ => by simp).isClosedEmbedding
                (continuous_const.sub continuous_id) (continuous_const.sub continuous_id))
          obtain ⟨M, hM⟩ := hks.isCompact.bddAbove_image hkt.norm.continuousOn
          refine (hrR_int.norm.const_mul (max M 0)).mono'
            (hkt.aestronglyMeasurable.mul hrR_m.aestronglyMeasurable) ?_
          filter_upwards with y
          by_cases hm : y ∈ tsupport (fun y => k (z - y))
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_right ((hM (mem_image_of_mem _ hm)).trans (le_max_left _ _))
              (norm_nonneg _)
          · rw [image_eq_zero_of_notMem_tsupport hm, norm_mul, norm_zero, zero_mul]
            exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
        rw [← ofReal_integral_eq_lintegral_ofReal h_int_y (Eventually.of_forall h_pos_y), ← hconv_z]
      simp_rw [heq_z]
      change (∫⁻ z : P, s.indicator (fun _ => (1 : ℝ≥0∞)) z * ENNReal.ofReal (r_ε z)) =
        (volume.withDensity (fun z => ENNReal.ofReal (r_ε z))) s
      rw [withDensity_apply _ hs, ← lintegral_indicator hs]
      refine lintegral_congr fun z => by by_cases hz : z ∈ s <;> simp [hz]
    · exact (((measurable_const.indicator hs).comp measurable_snd).mul
        (((hk_sm.continuous.measurable.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal).mul
          (hrR_m.ennreal_ofReal.comp measurable_fst))).aemeasurable
  have h_map_eq : (((νR.map toLp).prod κ).map (fun p : Phase × Phase => p.1 + p.2)) =
      ν_ε.map toLp := by
    rw [← h_P_eq]
    apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    have h1 : (((((νR.map toLp).prod κ : ProbabilityMeasure (Phase × Phase)) :
        Measure (Phase × Phase))).map (fun p : Phase × Phase => p.1 + p.2)) s =
        (((νR : Measure P).prod (κ_P : Measure P)).map (fun p : P × P => toLp (p.1 + p.2))) s := by
      have h_prod_map :
          ((((νR.map toLp).prod κ : ProbabilityMeasure (Phase × Phase)) : Measure (Phase × Phase))) =
            ((νR : Measure P).prod (κ_P : Measure P)).map (Prod.map toLp toLp) := by
        change (((νR.map toLp : ProbabilityMeasure Phase) : Measure Phase).prod
            (κ : Measure Phase)) = _
        rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
        refine Measure.ext_prod fun {u v} hu hv => ?_
        rw [Measure.map_apply (h_toLp_m.prodMap h_toLp_m) (hu.prod hv),
          Measure.prod_prod, Measure.map_apply h_toLp_m hu, Measure.map_apply h_toLp_m hv,
          show Prod.map toLp toLp ⁻¹' (u ×ˢ v) = (toLp ⁻¹' u) ×ˢ (toLp ⁻¹' v) from rfl,
          Measure.prod_prod]
      have hsum_Ph : Measurable (fun p : Phase × Phase => p.1 + p.2) := measurable_fst.add measurable_snd
      rw [h_prod_map, Measure.map_map hsum_Ph (h_toLp_m.prodMap h_toLp_m)]
      rfl
    have h2 : (Measure.map toLp (((((νR.prod κ_P).map (fun p : P × P => p.1 + p.2)) :
        ProbabilityMeasure P) : Measure P))) s =
        (((νR : Measure P).prod (κ_P : Measure P)).map (fun p : P × P => toLp (p.1 + p.2))) s := by
      have hsum_P : Measurable (fun p : P × P => p.1 + p.2) := measurable_fst.add measurable_snd
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_map h_toLp_m hsum_P]
      rfl
    rw [h1, ← h2]
  simpa only [h_map_eq] using
    wasserstein_two_add_convolution_le (νR.map toLp) κ (mul_nonneg (Real.sqrt_nonneg _) hε.1.le) hκ_supp

/-- Step 2 of Theorem A.7 (`thm:recovery`): Galilean compact-in-phase smoothing
of a bounded controlled curve `(νR, ρR, FR)` produces `(ν_ε, ρ_ε, F_ε)` with
uniform compact support on `[0, T]`, phase smoothness, `O(ε)` uniform `W₂`
approximation, weighted `L¹`, current `L¹`, and action convergence as `ε → 0⁺`,
and the quadratic entropy error bound `Ent ≤ Ent_R + C_R ε²`. -/
theorem galilean_compact_smoothing
    (T : ℝ) (hT : 0 ≤ T)
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (R : ℝ) (hR : 0 ≤ R)
    (νR : C(Icc 0 T, ProbabilityMeasure P))
    (ρR : Z → ℝ) (FR : Z → V)
    (hρR_m : Measurable ρR) (hFR_m : Measurable FR)
    (hρR_nn : ∀ p, 0 ≤ ρR p) (h_vac : ∀ p, ρR p = 0 → FR p = 0)
    (h_supp : ∀ p, p.2 ∉ Metric.closedBall (0 : P) R → ρR p = 0 ∧ FR p = 0)
    (hνR_vol : ∀ t : Icc 0 T,
      (νR t : Measure P) (Metric.closedBall (0 : P) R)ᶜ = 0 ∧
      (νR t : Measure P) = volume.withDensity (fun z => ENNReal.ofReal (ρR (t.1, z))))
    (hPDE : HasWeakDivergenceZero
      ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
      (fun p => (ρR p, (ρR p • p.2.2, -(ρR p • gradient U p.2.1) + FR p))))
    (hact : (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
      (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p)) < ⊤)
    (hent_fin : ∀ t : Icc 0 T,
      klDiv (νR t : Measure P) ((gibbsMeasure volume U hZ).prod (stdGaussian V)) ≠ ⊤ ∧
      klDiv ((νR t : Measure P).fst) (gibbsMeasure volume U hZ) ≠ ⊤) :
    let μ_X := gibbsMeasure volume U hZ
    let μ := μ_X.prod (stdGaussian V)
    let θ := compactRecoveryPhaseKernel d
    ∃ R₁ ≥ (0 : ℝ), ∃ C_R ≥ (0 : ℝ),
      ∃ (ν_ε : ∀ ε ∈ Ioc (0 : ℝ) 1, C(Icc 0 T, ProbabilityMeasure P))
        (ρ_ε : ℝ → Z → ℝ) (F_ε : ℝ → Z → V),
      (∀ (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1),
        Continuous (ρ_ε ε) ∧
        (∀ t : ℝ, ContDiff ℝ ∞ (fun z : P => ρ_ε ε (t, z))) ∧
        (∀ p, 0 ≤ ρ_ε ε p) ∧
        (∀ t : ℝ, (∫ z : P, ρ_ε ε (t, z)) = 1) ∧
        (∀ t : Icc 0 T, (ν_ε ε hε t : Measure P) =
          volume.withDensity (fun z => ENNReal.ofReal (ρ_ε ε (t.1, z)))) ∧
        (∀ p, ρ_ε ε p = 0 → F_ε ε p = 0) ∧
        (∀ t ∈ Icc 0 T, ∀ z ∉ Metric.closedBall (0 : P) R₁, ρ_ε ε (t, z) = 0) ∧
        (∀ p : Z, p.2 ∉ Metric.closedBall (0 : P) R₁ → F_ε ε p = 0) ∧
        (∀ p : Z, p.1 ∉ Ioo 0 T → F_ε ε p = 0) ∧
        (∀ (t : ℝ) (z : P), t ∈ Icc 0 T → ρ_ε ε (t, z) =
          ∫ y in Metric.closedBall (0 : P) R,
            scaledPhaseKernel θ ε (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) * ρR (t, y)) ∧
        (∀ (t : ℝ) (z : P), t ∈ Ioo 0 T → F_ε ε (t, z) =
          (∫ y in Metric.closedBall (0 : P) R,
            scaledPhaseKernel θ ε (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • FR (t, y)) +
            ρ_ε ε (t, z) • gradient U z.1 -
            (∫ y in Metric.closedBall (0 : P) R,
              scaledPhaseKernel θ ε (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) •
                (ρR (t, y) • gradient U y.1))) ∧
        HasWeakDivergenceZero ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩ volume
          (fun p => (ρ_ε ε p, (ρ_ε ε p • p.2.2, -(ρ_ε ε p • gradient U p.2.1) + F_ε ε p))) ∧
        Integrable (F_ε ε) (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume) ∧
        (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖F_ε ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε ε p)) < ⊤) ∧
      (∀ (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) (t : Icc 0 T),
        wasserstein 2 ((ν_ε ε hε t).map (WithLp.toLp 2)) ((νR t).map (WithLp.toLp 2)) ≤
          ENNReal.ofReal (Real.sqrt ((1 + T) ^ 2 + 1) * ε)) ∧
      Tendsto (fun ε : ℝ => ∫ p in Ioo 0 T ×ˢ (univ : Set P),
        (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * |ρ_ε ε p - ρR p|) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε : ℝ => ∫ p in Ioo 0 T ×ˢ (univ : Set P), ‖F_ε ε p - FR p‖) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε : ℝ => (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
        (‖F_ε ε p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρ_ε ε p)).toReal) (𝓝[>] 0)
        (𝓝 (∫⁻ p in Ioo 0 T ×ˢ (univ : Set P),
          (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p)).toReal) ∧
      (∀ (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) (t : Icc 0 T),
        klDiv (ν_ε ε hε t : Measure P) μ ≠ ⊤ ∧
        (klDiv (ν_ε ε hε t : Measure P) μ).toReal ≤ (klDiv (νR t : Measure P) μ).toReal + C_R * ε ^ 2 ∧
        klDiv ((ν_ε ε hε t : Measure P).fst) μ_X ≠ ⊤ ∧
        (klDiv ((ν_ε ε hε t : Measure P).fst) μ_X).toReal ≤
          (klDiv ((νR t : Measure P).fst) μ_X).toReal + C_R * ε ^ 2) := by
  classical
  let θ := compactRecoveryPhaseKernel d
  obtain ⟨hθ_sm, hcθ, hθ0, hmass, hθeven, hθsupp, _hθcent⟩ := compactRecoveryPhaseKernel_props d
  let R₁ : ℝ := R + T + 1
  have hR₁ : 0 ≤ R₁ := by linarith
  let ρ_ε : ℝ → Z → ℝ := fun ε p =>
    ∫ y, scaledPhaseKernel θ ε (p.2.1 - y.1 - p.1 • (p.2.2 - y.2), p.2.2 - y.2)
      ∂probabilityCurveKernel hT νR p.1
  let F_ε : ℝ → Z → V := fun ε p =>
    if p.1 ∈ Ioo 0 T then
      ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => FR (p.1, w))) p.2 +
        ρ_ε ε p • gradient U p.2.1 -
        ((fun y : P => scaledPhaseKernel θ ε (y.1 - p.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => ρR (p.1, w) • gradient U w.1)) p.2
    else 0
  have hd (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) := galilean_density_props hT hθ_sm hcθ hθ0 hmass hθeven
    hθsupp νR ρR hρR_m hρR_nn (fun p hp => (h_supp p hp).1) (fun t => (hνR_vol t).2) ε hε
  obtain ⟨ν_ε, h_pde_res⟩ := galilean_curve_pde_and_action T hT U hU R hR θ hθ_sm hcθ hθ0 hmass hθeven
    hθsupp νR ρR FR hρR_m hFR_m hρR_nn h_vac h_supp (fun t => (hνR_vol t).2) hPDE hact
  have hW2 (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) (t : Icc 0 T) :
      wasserstein 2 ((ν_ε ε hε t).map (WithLp.toLp 2)) ((νR t).map (WithLp.toLp 2)) ≤
        ENNReal.ofReal (Real.sqrt ((1 + T) ^ 2 + 1) * ε) := by
    have h_eq_prob : ν_ε ε hε t =
        ⟨volume.withDensity (fun z => ENNReal.ofReal (ρ_ε ε (t.1, z))),
          isProbabilityMeasure_withDensity_ofReal
            (Eventually.of_forall fun z => (hd ε hε).2.2.2.2.2.1 (t.1, z))
            ((hd ε hε).2.2.2.2.2.2.1 t.1)⟩ :=
      ProbabilityMeasure.toMeasure_injective ((h_pde_res ε hε).1 t)
    have hi_t : Integrable (fun z => ρR (t.1, z)) volume := by
      simpa only [projIcc_of_mem hT t.2] using (hd ε hε).1 t.1
    simpa only [← h_eq_prob] using galilean_w2_bound hT hθ_sm hcθ hθ0 hmass hθeven hθsupp (νR t)
      (fun z => ρR (t.1, z)) (hρR_m.comp (measurable_const.prodMk measurable_id))
      (fun z => hρR_nn (t.1, z)) hi_t (hνR_vol t).2
      (fun z => ρ_ε ε (t.1, z)) (fun z => (hd ε hε).2.2.2.2.2.1 (t.1, z))
      ((hd ε hε).2.2.2.2.2.2.1 t.1) t.2 hε ((hd ε hε).2.2.1 t)
  let ν_t : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_st : Measure Z := ν_t.prod volume
  have h_st_eq : (volume : Measure Z).restrict (Ioo 0 T ×ˢ (univ : Set P)) = μ_st := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hρR_st_i : Integrable ρR μ_st := by
    have hocc_wd : occupationMeasure hT νR = μ_st.withDensity (fun p => ENNReal.ofReal (ρR p)) :=
      occupationMeasure_eq_withDensity_prod_of_aemeasurable hT νR volume hρR_m.aemeasurable
        fun t => (hνR_vol t).2
    refine integrable_of_lintegral_ofReal_lt_top hρR_m.aestronglyMeasurable
      (Eventually.of_forall hρR_nn) ?_
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hocc_wd]
    exact measure_lt_top _ _
  have hact_st : (∫⁻ p, (‖FR p‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (ρR p) ∂μ_st) < ⊤ := by
    rwa [← h_st_eq]
  have hFR_st_i : Integrable FR μ_st :=
    integrable_field_of_real_action hρR_st_i (Eventually.of_forall hρR_nn)
      hFR_m.aestronglyMeasurable hact_st.ne
  have hL1_act := galilean_L1_and_action_tendsto T hT U hU θ hθ_sm hcθ hθ0 hmass R₁ hR₁ ρR FR
    hρR_st_i hρR_nn hFR_st_i.aestronglyMeasurable hact ρ_ε F_ε
    (fun ε hε t z ht => (hd ε hε).2.2.1 ⟨t, ht.1.le, ht.2.le⟩ z)
    (fun ε hε t z ht => by dsimp only [F_ε]; simp only [ht, ↓reduceIte])
    (fun p hp => h_supp p fun hmem => hp (Metric.closedBall_subset_closedBall (by linarith) hmem))
    (fun ε hε p => ⟨fun ht => (hd ε hε).2.2.2.2.2.2.2 p.1 ⟨ht.1.le, ht.2.le⟩ p.2,
      (h_pde_res ε hε).2.1 p⟩)
    (fun ε hε => (hd ε hε).2.2.2.2.2.1) (fun ε hε => (h_pde_res ε hε).2.2.1) h_vac
    (fun ε hε => (hd ε hε).2.2.2.1.measurable)
    (fun ε hε => (h_pde_res ε hε).2.2.2.2.1) (fun ε hε => (h_pde_res ε hε).2.2.2.2.2)
  have hEnt := galilean_entropy_taylor_bound T hT U hU hZ R hR θ hθ_sm hcθ hθ0 hmass hθeven
    hθsupp νR ρR hρR_m hρR_nn (fun p hp => (h_supp p hp).1) (fun t => (hνR_vol t).2) hent_fin
    ρ_ε (fun ε hε t z => (hd ε hε).2.2.1 t z)
    (fun ε hε t => ν_ε ε hε t) (fun ε hε t => (h_pde_res ε hε).1 t)
  obtain ⟨C_R, hC_R, hEnt_bnd⟩ := hEnt
  refine ⟨R₁, hR₁, C_R, hC_R, ν_ε, ρ_ε, F_ε, ?_, hW2, hL1_act.1, hL1_act.2.1,
    hL1_act.2.2, hEnt_bnd⟩
  intro ε hε
  obtain ⟨_, _, hρ_ε_conv_icc, hρ_ε_cont, hρ_ε_sm, hρ_ε_nn, hρ_ε_mass_t, hρ_ε_supp⟩ := hd ε hε
  obtain ⟨hν_vol, hF_supp, hF_vac, hPDE_ε, hF_i, hact_ε⟩ := h_pde_res ε hε
  refine ⟨hρ_ε_cont, hρ_ε_sm, hρ_ε_nn, hρ_ε_mass_t, hν_vol, hF_vac, hρ_ε_supp, hF_supp,
    fun p hp => by dsimp only [F_ε]; simp only [hp, ↓reduceIte], ?_, ?_,
    hPDE_ε, hF_i, hact_ε⟩
  · intro t z ht
    have hconv : ρ_ε ε (t, z) =
        ((fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => ρR (t, w))) z := hρ_ε_conv_icc ⟨t, ht⟩ z
    rw [hconv, galilean_conv_eq_integral]
    simp_rw [smul_eq_mul]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [(h_supp (t, y) hy).1, mul_zero]
  · intro t z ht
    dsimp only [F_ε]
    simp only [ht, ↓reduceIte]
    have hconv_eq (g : P → V) (hg : ∀ y ∉ Metric.closedBall (0 : P) R, g y = 0) :
        ((fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g) z =
          ∫ y in Metric.closedBall (0 : P) R,
            scaledPhaseKernel θ ε (z.1 - y.1 - t • (z.2 - y.2), z.2 - y.2) • g y := by
      rw [galilean_conv_eq_integral]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      rw [hg y hy, smul_zero]
    rw [hconv_eq (fun w => FR (t, w)) (fun y hy => (h_supp (t, y) hy).2),
      hconv_eq (fun w => ρR (t, w) • gradient U w.1) (fun y hy => by rw [(h_supp (t, y) hy).1, zero_smul])]

end MainTheorem

end SpaceTimeHWI.Kinetic

end



