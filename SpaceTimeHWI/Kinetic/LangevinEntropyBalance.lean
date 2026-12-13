/-
Li--Lu, arXiv:2611.04831v2, Proposition 4.8 (`prop:semigroup-paths`):
Langevin semigroup paths, space-time weak PDE, and exact entropy balance.
-/
module

public import SpaceTimeHWI.Kinetic.LangevinSemigroup
public import SpaceTimeHWI.Kinetic.ModifiedEntropy
public import SpaceTimeHWI.Frozen.EntropyChain
public import SpaceTimeHWI.Frozen.Superposition

import SpaceTimeHWI.Analysis.BoundedCoefficient
import SpaceTimeHWI.Analysis.EntropyTruncation
import SpaceTimeHWI.Analysis.Semiconvex
import SpaceTimeHWI.Analysis.SquareScoreActionEquality
import SpaceTimeHWI.Analysis.WeakGradient
import SpaceTimeHWI.Analysis.WeakGradientEnergy
import SpaceTimeHWI.Analysis.WeakGradientEnergyLSC
import SpaceTimeHWI.Analysis.WeakGradientLocality
import SpaceTimeHWI.Analysis.WeakWeightedSquare
import SpaceTimeHWI.Kinetic.CurveDensity
import SpaceTimeHWI.Kinetic.GibbsJointFields
import SpaceTimeHWI.Probability.Entropy
import SpaceTimeHWI.Probability.EntropyTruncation
import SpaceTimeHWI.Probability.GibbsWeakRatio
import SpaceTimeHWI.Probability.VelocityFisher
import SpaceTimeHWI.Probability.WeakGibbsScore
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Langevin semigroup paths and exact entropy balance (Proposition 4.8)

Proves Proposition 4.8 (`prop:semigroup-paths`) of Li--Lu (`arXiv:2611.04831v2`):
1. Truncated square-root primitives `ψ_n(r) = (1/2) ∫_0^r √(entropyCurvature n s) ds`
   and convexity/Taylor estimates for `entropyTruncation n`.
2. Resolvent and Yosida semigroup truncated entropy dissipation, passing through
   `m → ∞`, `L² → L¹`, and `n → ∞` via lower semicontinuity of `weakGradientEnergy`
   to prove finite time-integrated velocity Fisher information for every finite-entropy
   initial density.
3. Space-time weak Langevin Fokker--Planck identity for `langevinProbabilityCurve`.
4. Assembly of Proposition 4.8 via `weak_langevin_pde_iff_controlled_current`,
   frozen Lemma A.5 (`superposition_controlled_paths`), and frozen Proposition A.1
   (`entropy_chain_rule`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TopologicalSpace MetaMathlibExt
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open SpaceTimeHWI.Analysis SpaceTimeHWI.Probability SpaceTimeHWI.Paper
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology Distributions

namespace SpaceTimeHWI.Kinetic

set_option autoImplicit false

attribute [local instance] phaseVolume_isAddHaarMeasure phaseVolume_isNegInvariant

section SqrtEntropyPrimitive

/-! ### Section 1: Scalar truncated square-root primitives and convexity bounds -/

private noncomputable def sqrtEntropyCurvature (n : ℕ) (r : ℝ) : ℝ :=
  Real.sqrt (entropyCurvature n r)

private lemma sqrtEntropyCurvature_continuous (n : ℕ) :
    Continuous (sqrtEntropyCurvature n) :=
  (entropyCurvature_contDiff n).continuous.sqrt

private lemma sqrtEntropyCurvature_nonneg (n : ℕ) (r : ℝ) :
    0 ≤ sqrtEntropyCurvature n r :=
  Real.sqrt_nonneg _

private lemma sqrtEntropyCurvature_le (n : ℕ) (r : ℝ) :
    sqrtEntropyCurvature n r ≤ Real.sqrt ((n : ℝ) + 2) :=
  Real.sqrt_le_sqrt (entropyCurvature_le n r)

private lemma sqrtEntropyCurvature_zero_of_le_lower (n : ℕ) {r : ℝ}
    (hr : r ≤ 1 / ((n : ℝ) + 2)) : sqrtEntropyCurvature n r = 0 := by
  simp only [sqrtEntropyCurvature, entropyCurvature_zero_of_le_lower n hr, Real.sqrt_zero]

private lemma sqrtEntropyCurvature_zero_of_upper_le (n : ℕ) {r : ℝ}
    (hr : (n : ℝ) + 2 ≤ r) : sqrtEntropyCurvature n r = 0 := by
  have hc : entropyCutoff n r = 0 := entropyCutoff_zero_of_upper_le n hr
  simp only [sqrtEntropyCurvature, entropyCurvature, hc, zero_div, Real.sqrt_zero]

private noncomputable def halfSqrtEntropyPrimitive (n : ℕ) (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..r, sqrtEntropyCurvature n s

private lemma halfSqrtEntropyPrimitive_hasDerivAt (n : ℕ) (r : ℝ) :
    HasDerivAt (halfSqrtEntropyPrimitive n) ((1 / 2 : ℝ) * sqrtEntropyCurvature n r) r := by
  have hi : IntervalIntegrable (sqrtEntropyCurvature n) volume 0 r :=
    (sqrtEntropyCurvature_continuous n).intervalIntegrable 0 r
  have hm := intervalIntegral.integral_hasDerivAt_right hi
    (sqrtEntropyCurvature_continuous n).aestronglyMeasurable.stronglyMeasurableAtFilter
    (sqrtEntropyCurvature_continuous n).continuousAt
  exact hm.const_mul (1 / 2 : ℝ)

private lemma halfSqrtEntropyPrimitive_deriv (n : ℕ) (r : ℝ) :
    deriv (halfSqrtEntropyPrimitive n) r = (1 / 2 : ℝ) * sqrtEntropyCurvature n r :=
  (halfSqrtEntropyPrimitive_hasDerivAt n r).deriv

private lemma halfSqrtEntropyPrimitive_contDiff_one (n : ℕ) :
    ContDiff ℝ 1 (halfSqrtEntropyPrimitive n) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun r => (halfSqrtEntropyPrimitive_hasDerivAt n r).differentiableAt, ?_⟩
  have heq : deriv (halfSqrtEntropyPrimitive n) = fun r => (1 / 2 : ℝ) * sqrtEntropyCurvature n r :=
    funext (halfSqrtEntropyPrimitive_deriv n)
  rw [heq]
  exact continuous_const.mul (sqrtEntropyCurvature_continuous n)

private lemma halfSqrtEntropyPrimitive_zero_of_le_lower (n : ℕ) {r : ℝ}
    (hr : r ≤ 1 / ((n : ℝ) + 2)) : halfSqrtEntropyPrimitive n r = 0 := by
  have hint : (∫ s in (0 : ℝ)..r, sqrtEntropyCurvature n s) = 0 := by
    have h0 : (∫ s in (0 : ℝ)..r, sqrtEntropyCurvature n s) = ∫ _s in (0 : ℝ)..r, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      have hsr : s ≤ 1 / ((n : ℝ) + 2) := by
        rw [Set.mem_uIoc] at hs
        rcases hs with h1 | h2
        · exact h1.2.trans hr
        · exact h2.2.trans (by positivity)
      exact sqrtEntropyCurvature_zero_of_le_lower n hsr
    rw [h0, intervalIntegral.integral_zero]
  simp only [halfSqrtEntropyPrimitive, hint, mul_zero]

private lemma halfSqrtEntropyPrimitive_nonneg (n : ℕ) (r : ℝ) :
    0 ≤ halfSqrtEntropyPrimitive n r := by
  rcases le_total r 0 with hr | hr
  · rw [halfSqrtEntropyPrimitive_zero_of_le_lower n (hr.trans (by positivity))]
  · refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg hr fun s _ => sqrtEntropyCurvature_nonneg n s

private lemma halfSqrtEntropyPrimitive_lipschitz (n : ℕ) (r s : ℝ) :
    |halfSqrtEntropyPrimitive n r - halfSqrtEntropyPrimitive n s| ≤
      ((1 / 2 : ℝ) * Real.sqrt ((n : ℝ) + 2)) * |r - s| := by
  let L : ℝ≥0 := ⟨(1 / 2 : ℝ) * Real.sqrt ((n : ℝ) + 2), by positivity⟩
  have hlip : LipschitzWith L (halfSqrtEntropyPrimitive n) := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun x => (halfSqrtEntropyPrimitive_hasDerivAt n x).differentiableAt) fun x => ?_
    change ‖deriv (halfSqrtEntropyPrimitive n) x‖ ≤ (L : ℝ)
    rw [halfSqrtEntropyPrimitive_deriv n x, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by positivity) (sqrtEntropyCurvature_nonneg n x))]
    exact mul_le_mul_of_nonneg_left (sqrtEntropyCurvature_le n x) (by positivity)
  have h := hlip.dist_le_mul r s
  rw [Real.dist_eq, Real.dist_eq] at h
  exact h

private lemma halfSqrtEntropyPrimitive_le_sqrt (n : ℕ) {r : ℝ} (_hr : 0 ≤ r) :
    halfSqrtEntropyPrimitive n r ≤ Real.sqrt r := by
  let a : ℝ := 1 / ((n : ℝ) + 2)
  have ha : 0 < a := by dsimp only [a]; positivity
  rcases le_or_gt r a with hra | hra
  · rw [halfSqrtEntropyPrimitive_zero_of_le_lower n hra]
    exact Real.sqrt_nonneg r
  · have hsplit : (∫ s in (0 : ℝ)..r, sqrtEntropyCurvature n s) =
        (∫ s in (0 : ℝ)..a, sqrtEntropyCurvature n s) +
          ∫ s in a..r, sqrtEntropyCurvature n s :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((sqrtEntropyCurvature_continuous n).intervalIntegrable 0 a)
        ((sqrtEntropyCurvature_continuous n).intervalIntegrable a r)).symm
    have hzero : (∫ s in (0 : ℝ)..a, sqrtEntropyCurvature n s) = 0 := by
      have hp := halfSqrtEntropyPrimitive_zero_of_le_lower n (le_refl a)
      dsimp only [halfSqrtEntropyPrimitive] at hp
      linarith
    have hupper : (∫ s in a..r, sqrtEntropyCurvature n s) ≤
        ∫ s in a..r, (Real.sqrt s)⁻¹ := by
      have hcont_inv : ContinuousOn (fun s : ℝ => (Real.sqrt s)⁻¹) (Icc a r) :=
        (Real.continuous_sqrt.continuousOn.inv₀ fun s hs =>
          (Real.sqrt_pos.mpr (lt_of_lt_of_le ha hs.1)).ne')
      refine intervalIntegral.integral_mono_on hra.le
        ((sqrtEntropyCurvature_continuous n).intervalIntegrable a r)
        (hcont_inv.mono (by rw [uIcc_of_le hra.le])).intervalIntegrable fun s hs => ?_
      have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
      dsimp only [sqrtEntropyCurvature, entropyCurvature]
      have hle1 : entropyCutoff n s * s⁻¹ ≤ s⁻¹ := by
        calc entropyCutoff n s * s⁻¹ ≤ 1 * s⁻¹ :=
            mul_le_mul_of_nonneg_right (entropyCutoff_le_one n s) (inv_nonneg.mpr hs_pos.le)
          _ = s⁻¹ := one_mul _
      exact (Real.sqrt_le_sqrt hle1).trans_eq (Real.sqrt_inv s)
    have hftc : (1 / 2 : ℝ) * (∫ s in a..r, (Real.sqrt s)⁻¹) = Real.sqrt r - Real.sqrt a := by
      have hderiv : ∀ s ∈ uIcc a r, HasDerivAt Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt s)⁻¹) s := by
        intro s hs
        rw [uIcc_of_le hra.le] at hs
        have hs0 : s ≠ 0 := (lt_of_lt_of_le ha hs.1).ne'
        simpa only [one_div, mul_inv_rev, mul_comm] using Real.hasDerivAt_sqrt hs0
      have hint_inv : IntervalIntegrable (fun s => (1 / 2 : ℝ) * (Real.sqrt s)⁻¹) volume a r :=
        ((Real.continuous_sqrt.continuousOn.inv₀ fun s hs =>
          (Real.sqrt_pos.mpr (lt_of_lt_of_le ha ((uIcc_of_le hra.le ▸ hs).1))).ne').const_mul
          (1 / 2 : ℝ)).intervalIntegrable
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv
    calc
      halfSqrtEntropyPrimitive n r
        = (1 / 2 : ℝ) * (∫ s in a..r, sqrtEntropyCurvature n s) := by
            dsimp only [halfSqrtEntropyPrimitive]
            rw [hsplit, hzero, zero_add]
      _ ≤ (1 / 2 : ℝ) * (∫ s in a..r, (Real.sqrt s)⁻¹) :=
            mul_le_mul_of_nonneg_left hupper (by positivity)
      _ = Real.sqrt r - Real.sqrt a := hftc
      _ ≤ Real.sqrt r := sub_le_self _ (Real.sqrt_nonneg a)

private lemma halfSqrtEntropyPrimitive_le_const (n : ℕ) (r : ℝ) :
    halfSqrtEntropyPrimitive n r ≤ Real.sqrt ((n : ℝ) + 2) := by
  let b : ℝ := (n : ℝ) + 2
  rcases le_total r 0 with hr0 | hr0
  · rw [halfSqrtEntropyPrimitive_zero_of_le_lower n (hr0.trans (by positivity))]
    exact Real.sqrt_nonneg _
  · rcases le_total r b with hrb | hrb
    · exact (halfSqrtEntropyPrimitive_le_sqrt n hr0).trans (Real.sqrt_le_sqrt hrb)
    · have hsplit : (∫ s in (0 : ℝ)..r, sqrtEntropyCurvature n s) =
          (∫ s in (0 : ℝ)..b, sqrtEntropyCurvature n s) +
            ∫ s in b..r, sqrtEntropyCurvature n s :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((sqrtEntropyCurvature_continuous n).intervalIntegrable 0 b)
          ((sqrtEntropyCurvature_continuous n).intervalIntegrable b r)).symm
      have hzero : (∫ s in b..r, sqrtEntropyCurvature n s) = 0 := by
        have h0 : (∫ s in b..r, sqrtEntropyCurvature n s) = ∫ _s in b..r, (0 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with s hs
          rw [uIoc_of_le hrb] at hs
          exact sqrtEntropyCurvature_zero_of_upper_le n hs.1.le
        rw [h0, intervalIntegral.integral_zero]
      calc
        halfSqrtEntropyPrimitive n r
          = halfSqrtEntropyPrimitive n b := by
              dsimp only [halfSqrtEntropyPrimitive]
              rw [hsplit, hzero, add_zero]
        _ ≤ Real.sqrt b := halfSqrtEntropyPrimitive_le_sqrt n (by dsimp only [b]; positivity)

private lemma halfSqrtEntropyPrimitive_tendsto_sqrt {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n => halfSqrtEntropyPrimitive n r) atTop (𝓝 (Real.sqrt r)) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp only [Real.sqrt_zero]
    refine tendsto_const_nhds.congr fun n => ?_
    exact (halfSqrtEntropyPrimitive_zero_of_le_lower n (by positivity)).symm
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min (r / 2) ((ε / 2) ^ 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_lt : δ < r := (min_le_left _ _).trans_lt (by linarith)
    have hsqrt_δ : Real.sqrt δ ≤ ε / 2 := by
      have h1 : δ ≤ (ε / 2) ^ 2 := min_le_right _ _
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (entropyCutoff_eventually_eq_one_on_Icc (u := r) hδ_pos)
    refine ⟨N, fun n hn => ?_⟩
    have hcut : ∀ s ∈ Icc δ r, entropyCutoff n s = 1 := hN n hn
    have hlower : Real.sqrt r - Real.sqrt δ ≤ halfSqrtEntropyPrimitive n r := by
      have hsplit : (∫ s in (0 : ℝ)..r, sqrtEntropyCurvature n s) =
          (∫ s in (0 : ℝ)..δ, sqrtEntropyCurvature n s) +
            ∫ s in δ..r, sqrtEntropyCurvature n s :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((sqrtEntropyCurvature_continuous n).intervalIntegrable 0 δ)
          ((sqrtEntropyCurvature_continuous n).intervalIntegrable δ r)).symm
      have h0δ : 0 ≤ ∫ s in (0 : ℝ)..δ, sqrtEntropyCurvature n s :=
        intervalIntegral.integral_nonneg hδ_pos.le fun s _ => sqrtEntropyCurvature_nonneg n s
      have heq_δr : (∫ s in δ..r, sqrtEntropyCurvature n s) = ∫ s in δ..r, (Real.sqrt s)⁻¹ := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with s hs
        rw [uIoc_of_le hδ_lt.le] at hs
        dsimp only [sqrtEntropyCurvature, entropyCurvature]
        rw [hcut s ⟨hs.1.le, hs.2⟩, one_div, Real.sqrt_inv]
      have hftc : (1 / 2 : ℝ) * (∫ s in δ..r, (Real.sqrt s)⁻¹) = Real.sqrt r - Real.sqrt δ := by
        have hderiv : ∀ s ∈ uIcc δ r, HasDerivAt Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt s)⁻¹) s := by
          intro s hs
          rw [uIcc_of_le hδ_lt.le] at hs
          have hs0 : s ≠ 0 := (lt_of_lt_of_le hδ_pos hs.1).ne'
          simpa only [one_div, mul_inv_rev, mul_comm] using Real.hasDerivAt_sqrt hs0
        have hint_inv : IntervalIntegrable (fun s => (1 / 2 : ℝ) * (Real.sqrt s)⁻¹) volume δ r :=
          ((Real.continuous_sqrt.continuousOn.inv₀ fun s hs =>
            (Real.sqrt_pos.mpr (lt_of_lt_of_le hδ_pos ((uIcc_of_le hδ_lt.le ▸ hs).1))).ne').const_mul
            (1 / 2 : ℝ)).intervalIntegrable
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv
      dsimp only [halfSqrtEntropyPrimitive]
      rw [hsplit, mul_add]
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) h0δ]
    have hupper := halfSqrtEntropyPrimitive_le_sqrt n hr_pos.le
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hupper), neg_sub]
    linarith

private lemma deriv_entropyTruncation_monotone (n : ℕ) :
    Monotone (deriv (entropyTruncation n)) := by
  refine monotone_of_deriv_nonneg (fun r => (entropyTruncation_deriv_hasDerivAt n r).differentiableAt)
    fun r => ?_
  rw [entropyTruncation_second_deriv]
  exact entropyCurvature_nonneg n r

private lemma entropyTruncation_convex_ineq (n : ℕ) (a b : ℝ) :
    deriv (entropyTruncation n) a * (b - a) ≤
      entropyTruncation n b - entropyTruncation n a := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (entropyTruncation n)
      (fun x => ∫ s in (1 : ℝ)..x, entropyCurvature n s)
      hab (fun r _ => (entropyTruncation_hasDerivAt n r).continuousAt.continuousWithinAt)
      (fun r _ => entropyTruncation_hasDerivAt n r)
    have heq : entropyTruncation n b - entropyTruncation n a = deriv (entropyTruncation n) c * (b - a) := by
      have h1 : (entropyTruncation n b - entropyTruncation n a) / (b - a) = deriv (entropyTruncation n) c := by
        rw [entropyTruncation_deriv]; exact hslope.symm
      exact (div_eq_iff (sub_pos.mpr hab).ne').mp h1
    rw [heq]
    exact mul_le_mul_of_nonneg_right (deriv_entropyTruncation_monotone n hc.1.le) (sub_pos.mpr hab).le
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (entropyTruncation n)
      (fun x => ∫ s in (1 : ℝ)..x, entropyCurvature n s)
      hba (fun r _ => (entropyTruncation_hasDerivAt n r).continuousAt.continuousWithinAt)
      (fun r _ => entropyTruncation_hasDerivAt n r)
    have heq : entropyTruncation n b - entropyTruncation n a = deriv (entropyTruncation n) c * (b - a) := by
      have h1 : (entropyTruncation n a - entropyTruncation n b) / (a - b) = deriv (entropyTruncation n) c := by
        rw [entropyTruncation_deriv]; exact hslope.symm
      have h2 := (div_eq_iff (sub_pos.mpr hba).ne').mp h1
      linarith
    rw [heq]
    have hle : deriv (entropyTruncation n) c ≤ deriv (entropyTruncation n) a :=
      deriv_entropyTruncation_monotone n hc.2.le
    nlinarith [sub_neg.mpr hba]

private lemma entropyTruncation_taylor_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a b : ℝ,
        |entropyTruncation n b - entropyTruncation n a - deriv (entropyTruncation n) a * (b - a)| ≤
          C * (b - a) ^ 2 := by
  obtain ⟨C, hC, _, hsecond, _⟩ := entropyTruncation_bounded_derivatives_and_growth n
  let L : ℝ≥0 := ⟨C, hC⟩
  have hderiv_lip : LipschitzWith L (deriv (entropyTruncation n)) := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun r => (entropyTruncation_deriv_hasDerivAt n r).differentiableAt) fun r => ?_
    change ‖deriv (deriv (entropyTruncation n)) r‖ ≤ C
    rw [Real.norm_eq_abs]
    exact hsecond r
  refine ⟨C, hC, fun a b => ?_⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (entropyTruncation n)
      (fun x => ∫ s in (1 : ℝ)..x, entropyCurvature n s)
      hab (fun r _ => (entropyTruncation_hasDerivAt n r).continuousAt.continuousWithinAt)
      (fun r _ => entropyTruncation_hasDerivAt n r)
    have hdiff : entropyTruncation n b - entropyTruncation n a - deriv (entropyTruncation n) a * (b - a) =
        (deriv (entropyTruncation n) c - deriv (entropyTruncation n) a) * (b - a) := by
      have h1 : (entropyTruncation n b - entropyTruncation n a) / (b - a) = deriv (entropyTruncation n) c := by
        rw [entropyTruncation_deriv]; exact hslope.symm
      rw [(div_eq_iff (sub_pos.mpr hab).ne').mp h1]
      ring
    have hcd : |deriv (entropyTruncation n) c - deriv (entropyTruncation n) a| ≤ C * |c - a| := by
      have h0 := hderiv_lip.dist_le_mul c a
      rw [Real.dist_eq, Real.dist_eq] at h0
      exact h0
    have hca : |c - a| ≤ |b - a| := by
      rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr hab)]
      exact sub_le_sub_right hc.2.le a
    rw [hdiff, abs_mul]
    calc
      |deriv (entropyTruncation n) c - deriv (entropyTruncation n) a| * |b - a|
        ≤ (C * |c - a|) * |b - a| := mul_le_mul_of_nonneg_right hcd (abs_nonneg _)
      _ ≤ (C * |b - a|) * |b - a| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hca hC) (abs_nonneg _)
      _ = C * (b - a) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (entropyTruncation n)
      (fun x => ∫ s in (1 : ℝ)..x, entropyCurvature n s)
      hba (fun r _ => (entropyTruncation_hasDerivAt n r).continuousAt.continuousWithinAt)
      (fun r _ => entropyTruncation_hasDerivAt n r)
    have hdiff : entropyTruncation n b - entropyTruncation n a - deriv (entropyTruncation n) a * (b - a) =
        (deriv (entropyTruncation n) c - deriv (entropyTruncation n) a) * (b - a) := by
      have h1 : (entropyTruncation n a - entropyTruncation n b) / (a - b) = deriv (entropyTruncation n) c := by
        rw [entropyTruncation_deriv]; exact hslope.symm
      have h2 := (div_eq_iff (sub_pos.mpr hba).ne').mp h1
      linarith
    have hcd : |deriv (entropyTruncation n) c - deriv (entropyTruncation n) a| ≤ C * |c - a| := by
      have h0 := hderiv_lip.dist_le_mul c a
      rw [Real.dist_eq, Real.dist_eq] at h0
      exact h0
    have hca : |c - a| ≤ |b - a| := by
      rw [abs_sub_comm c a, abs_sub_comm b a,
        abs_of_pos (sub_pos.mpr hc.2), abs_of_pos (sub_pos.mpr hba)]
      exact sub_le_sub_left hc.1.le a
    rw [hdiff, abs_mul]
    calc
      |deriv (entropyTruncation n) c - deriv (entropyTruncation n) a| * |b - a|
        ≤ (C * |c - a|) * |b - a| := mul_le_mul_of_nonneg_right hcd (abs_nonneg _)
      _ ≤ (C * |b - a|) * |b - a| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hca hC) (abs_nonneg _)
      _ = C * (b - a) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

end SqrtEntropyPrimitive

section ResolventAndYosidaEntropy

/-! ### Section 2: Resolvent & Yosida entropy dissipation and finite velocity Fisher information -/

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V

private lemma inner_phaseVelGrad' {φ : P → ℝ} {z : P} (hφ : DifferentiableAt ℝ φ z) (w : V) :
    ⟪phaseVelGrad φ z, w⟫ = fderiv ℝ φ z (0, w) := by
  have hs : HasFDerivAt (fun v : V => φ (z.1, v))
      ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ V V)) z.2 :=
    hφ.hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  rw [phaseVelGrad, inner_gradient_left, hs.fderiv, ContinuousLinearMap.comp_apply]
  rfl

private lemma continuous_phaseVelGrad' {φ : P → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (phaseVelGrad φ) := by
  have heq : phaseVelGrad φ = fun z =>
      (InnerProductSpace.toDual ℝ V).symm ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ V V)) := by
    funext z
    apply ext_inner_right ℝ
    intro w
    rw [inner_phaseVelGrad' (hφ.differentiable one_ne_zero z) w,
      InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]
    rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ V).symm.continuous.comp
    (((ContinuousLinearMap.compL ℝ V P ℝ).flip (ContinuousLinearMap.inr ℝ V V)).continuous.comp
      (hφ.continuous_fderiv one_ne_zero))

private lemma gibbs_prod_ac_volume (U : V → ℝ)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume) :
    (gibbsMeasure volume U hZ).prod (stdGaussian V) ≪ volume := by
  rw [gibbs_prod_stdGaussian_eq_withDensity U hZ]
  exact withDensity_absolutelyContinuous _ _

private lemma volume_ac_gibbs_prod (U : V → ℝ) (hU : ContDiff ℝ ∞ U)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume) :
    volume ≪ (gibbsMeasure volume U hZ).prod (stdGaussian V) := by
  rw [gibbs_prod_stdGaussian_eq_withDensity U hZ]
  exact withDensity_absolutelyContinuous'
    (contDiff_gibbs_phase_density U hU).continuous.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (gibbs_phase_density_pos U hZ z)).ne')

private lemma norm_toLp_V_sq_eq_integral_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → V} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ :=
  norm_toLp_sq_eq_integral_norm_sq hf

private lemma memLp_smul_bounded_of_memLp
    {μ : Measure P} [IsFiniteMeasure μ]
    {a : ℝ → ℝ} (ha : Continuous a) {C : ℝ} (hC : ∀ r, |a r| ≤ C)
    (u : Lp ℝ 2 μ) (G : Lp V 2 μ) :
    MemLp (fun z => a ((u : P → ℝ) z) • (G : P → V) z) 2 μ := by
  have hm : AEStronglyMeasurable (fun z => a ((u : P → ℝ) z) • (G : P → V) z) μ :=
    (ha.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).smul (Lp.aestronglyMeasurable G)
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  refine ((Lp.memLp G).const_smul (max C 0)).mono hm (Eventually.of_forall fun z => ?_)
  change ‖a ((u : P → ℝ) z) • (G : P → V) z‖ ≤ ‖(max C 0) • (G : P → V) z‖
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hC0]
  exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) (norm_nonneg _)

private lemma tendsto_L2_smul_of_tendsto_L2
    {μ : Measure P} [IsProbabilityMeasure μ] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → Lp ℝ 2 μ} {u₀ : Lp ℝ 2 μ}
    {G : ι → Lp V 2 μ} {G₀ : Lp V 2 μ}
    (hu : Tendsto u l (𝓝 u₀)) (hG : Tendsto G l (𝓝 G₀))
    {a : ℝ → ℝ} (ha : Continuous a) {C : ℝ} (hC : ∀ r, |a r| ≤ C) :
    Tendsto
      (fun i => (memLp_smul_bounded_of_memLp ha hC (u i) (G i)).toLp
        (fun z => a ((u i : P → ℝ) z) • (G i : P → V) z))
      l
      (𝓝 ((memLp_smul_bounded_of_memLp ha hC u₀ G₀).toLp
        (fun z => a ((u₀ : P → ℝ) z) • (G₀ : P → V) z))) := by
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have hint_sq : Integrable (fun z => ‖(G₀ : P → V) z‖ ^ 2) μ :=
    (Lp.memLp G₀).norm.integrable_sq
  have hterm1 : Tendsto (fun i =>
      ‖(memLp_smul_bounded_of_memLp ha hC (u i) (G i)).toLp
          (fun z => a ((u i : P → ℝ) z) • (G i : P → V) z) -
        (memLp_smul_bounded_of_memLp ha hC (u i) G₀).toLp
          (fun z => a ((u i : P → ℝ) z) • (G₀ : P → V) z)‖) l (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_)
      (by simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hG).const_mul (max C 0))
    have hsub_lp :
        (memLp_smul_bounded_of_memLp ha hC (u i) (G i)).toLp
            (fun z => a ((u i : P → ℝ) z) • (G i : P → V) z) -
          (memLp_smul_bounded_of_memLp ha hC (u i) G₀).toLp
            (fun z => a ((u i : P → ℝ) z) • (G₀ : P → V) z) =
          (memLp_smul_bounded_of_memLp ha hC (u i) (G i - G₀)).toLp
            (fun z => a ((u i : P → ℝ) z) • ((G i - G₀ : Lp V 2 μ) : P → V) z) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub
          ((memLp_smul_bounded_of_memLp ha hC (u i) (G i)).toLp _)
          ((memLp_smul_bounded_of_memLp ha hC (u i) G₀).toLp _),
        (memLp_smul_bounded_of_memLp ha hC (u i) (G i)).coeFn_toLp,
        (memLp_smul_bounded_of_memLp ha hC (u i) G₀).coeFn_toLp,
        (memLp_smul_bounded_of_memLp ha hC (u i) (G i - G₀)).coeFn_toLp,
        Lp.coeFn_sub (G i) G₀] with z h0 h1 h2 h3 h4
      rw [h0, Pi.sub_apply, h1, h2, h3, h4, Pi.sub_apply, smul_sub]
    have hsq_le :
        ‖(memLp_smul_bounded_of_memLp ha hC (u i) (G i - G₀)).toLp
            (fun z => a ((u i : P → ℝ) z) • ((G i - G₀ : Lp V 2 μ) : P → V) z)‖ ^ 2 ≤
          ((max C 0) * ‖G i - G₀‖) ^ 2 := by
      rw [norm_toLp_V_sq_eq_integral_sq, mul_pow]
      conv_rhs =>
        rw [← Lp.toLp_coeFn (G i - G₀) (Lp.memLp (G i - G₀)), norm_toLp_V_sq_eq_integral_sq]
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        ((Lp.memLp (G i - G₀)).norm.integrable_sq.const_mul _) (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith [abs_nonneg (a ((u i : P → ℝ) z)), hC ((u i : P → ℝ) z), le_max_left C 0])
          ((hC _).trans (le_max_left _ _)))
        (sq_nonneg _)
    rw [hsub_lp]
    exact le_of_sq_le_sq hsq_le (mul_nonneg hC0 (norm_nonneg _))
  have hterm2 : Tendsto (fun i =>
      ‖(memLp_smul_bounded_of_memLp ha hC (u i) G₀).toLp
          (fun z => a ((u i : P → ℝ) z) • (G₀ : P → V) z) -
        (memLp_smul_bounded_of_memLp ha hC u₀ G₀).toLp
          (fun z => a ((u₀ : P → ℝ) z) • (G₀ : P → V) z)‖) l (𝓝 0) := by
    have heLp : Tendsto (fun i => eLpNorm ((u i : P → ℝ) - (u₀ : P → ℝ)) 2 μ) l (𝓝 0) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun i => (u i : P → ℝ))
        (fun i => Lp.memLp (u i)) (u₀ : P → ℝ) (Lp.memLp u₀)).mp
        (by simpa only [Lp.toLp_coeFn] using hu)
    have hmeas : TendstoInMeasure μ (fun i z => (u i : P → ℝ) z) l (u₀ : P → ℝ) :=
      tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) heLp
    apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, _, hms_ae⟩ := (hmeas.comp hns).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    have hsq_tend : Tendsto (fun k =>
        ∫ z, ‖(a ((u (ns (ms k)) : P → ℝ) z) - a ((u₀ : P → ℝ) z)) • (G₀ : P → V) z‖ ^ 2 ∂μ)
        atTop (𝓝 0) := by
      have hfm (k : ℕ) : AEStronglyMeasurable
          (fun z => ‖(a ((u (ns (ms k)) : P → ℝ) z) - a ((u₀ : P → ℝ) z)) • (G₀ : P → V) z‖ ^ 2) μ :=
        (((ha.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).sub
          (ha.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))).smul
          (Lp.aestronglyMeasurable G₀)).norm.pow 2
      have hbound (k : ℕ) : ∀ᵐ z ∂μ,
          ‖‖(a ((u (ns (ms k)) : P → ℝ) z) - a ((u₀ : P → ℝ) z)) • (G₀ : P → V) z‖ ^ 2‖ ≤
            (2 * max C 0) ^ 2 * ‖(G₀ : P → V) z‖ ^ 2 := by
        filter_upwards with z
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow]
        have hadiff : |a ((u (ns (ms k)) : P → ℝ) z) - a ((u₀ : P → ℝ) z)| ≤ 2 * max C 0 := by
          have h1 := (hC ((u (ns (ms k)) : P → ℝ) z)).trans (le_max_left C 0)
          have h2 := (hC ((u₀ : P → ℝ) z)).trans (le_max_left C 0)
          linarith [abs_sub (a ((u (ns (ms k)) : P → ℝ) z)) (a ((u₀ : P → ℝ) z))]
        exact mul_le_mul_of_nonneg_right
          (sq_le_sq' (by linarith [abs_nonneg (a ((u (ns (ms k)) : P → ℝ) z) - a ((u₀ : P → ℝ) z))])
            hadiff)
          (sq_nonneg _)
      have hpt : ∀ᵐ z ∂μ, Tendsto (fun k =>
          ‖(a ((u (ns (ms k)) : P → ℝ) z) - a ((u₀ : P → ℝ) z)) • (G₀ : P → V) z‖ ^ 2)
          atTop (𝓝 0) := by
        filter_upwards [hms_ae] with z hz
        have hlim : Tendsto (fun k =>
            ‖(a ((u (ns (ms k)) : P → ℝ) z) - a ((u₀ : P → ℝ) z)) • (G₀ : P → V) z‖ ^ 2)
            atTop (𝓝 (‖(a ((u₀ : P → ℝ) z) - a ((u₀ : P → ℝ) z)) • (G₀ : P → V) z‖ ^ 2)) :=
          ((((ha.tendsto _).comp hz).sub tendsto_const_nhds).smul tendsto_const_nhds).norm.pow 2
        simpa only [sub_self, zero_smul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] using hlim
      simpa only [integral_zero] using
        tendsto_integral_of_dominated_convergence
          (fun z => (2 * max C 0) ^ 2 * ‖(G₀ : P → V) z‖ ^ 2)
          hfm (hint_sq.const_mul _) hbound hpt
    have heq_sq (k : ℕ) :
        ‖(memLp_smul_bounded_of_memLp ha hC (u (ns (ms k))) G₀).toLp
            (fun z => a ((u (ns (ms k)) : P → ℝ) z) • (G₀ : P → V) z) -
          (memLp_smul_bounded_of_memLp ha hC u₀ G₀).toLp
            (fun z => a ((u₀ : P → ℝ) z) • (G₀ : P → V) z)‖ ^ 2 =
          ∫ z, ‖(a ((u (ns (ms k)) : P → ℝ) z) - a ((u₀ : P → ℝ) z)) • (G₀ : P → V) z‖ ^ 2 ∂μ := by
      have hm1 := memLp_smul_bounded_of_memLp ha hC (u (ns (ms k))) G₀
      have hm2 := memLp_smul_bounded_of_memLp ha hC u₀ G₀
      rw [← MemLp.toLp_sub hm1 hm2, norm_toLp_V_sq_eq_integral_sq]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only [Pi.sub_apply]
      rw [sub_smul]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
    refine hsqrt.congr fun k => ?_
    rw [← heq_sq k, Real.sqrt_sq (norm_nonneg _)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_)
    (by simpa only [add_zero] using hterm1.add hterm2)
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

private lemma memLp_halfSqrtEntropyPrimitive
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : Measure P} [IsFiniteMeasure μ] (n : ℕ) (u : Lp ℝ p μ) :
    MemLp (fun z => halfSqrtEntropyPrimitive n ((u : P → ℝ) z)) 2 μ := by
  have hm : AEStronglyMeasurable (fun z => halfSqrtEntropyPrimitive n ((u : P → ℝ) z)) μ :=
    (halfSqrtEntropyPrimitive_contDiff_one n).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)
  refine (memLp_const (Real.sqrt ((n : ℝ) + 2))).mono hm (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (halfSqrtEntropyPrimitive_nonneg n _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact halfSqrtEntropyPrimitive_le_const n _

private noncomputable def halfSqrtLp_L2
    {μ : Measure P} [IsFiniteMeasure μ] (n : ℕ) (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (memLp_halfSqrtEntropyPrimitive n u).toLp _

private noncomputable def halfSqrtLp_L1
    {μ : Measure P} [IsFiniteMeasure μ] (n : ℕ) (u : Lp ℝ 1 μ) : Lp ℝ 2 μ :=
  (memLp_halfSqrtEntropyPrimitive n u).toLp _

private lemma continuous_halfSqrtLp_L2
    {μ : Measure P} [IsProbabilityMeasure μ] (n : ℕ) :
    Continuous (halfSqrtLp_L2 (μ := μ) n) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  let L : ℝ := (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) + 2) + 1
  have hL : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL, fun {v} huv => ?_⟩
  rw [dist_eq_norm] at huv ⊢
  have hsq : ‖halfSqrtLp_L2 n v - halfSqrtLp_L2 n u‖ ^ 2 ≤ (L * ‖v - u‖) ^ 2 := by
    have hm1 := memLp_halfSqrtEntropyPrimitive n v
    have hm2 := memLp_halfSqrtEntropyPrimitive n u
    change ‖hm1.toLp _ - hm2.toLp _‖ ^ 2 ≤ _
    rw [← MemLp.toLp_sub hm1 hm2, norm_toLp_sq_eq_integral_norm_sq, mul_pow]
    conv_rhs => rw [← Lp.toLp_coeFn (v - u) (Lp.memLp (v - u)), norm_toLp_sq_eq_integral_norm_sq]
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      ((Lp.memLp (v - u)).norm.integrable_sq.const_mul _) ?_
    filter_upwards [Lp.coeFn_sub v u] with z hz
    dsimp only [Pi.sub_apply]
    rw [hz, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    have hlip := halfSqrtEntropyPrimitive_lipschitz n ((v : P → ℝ) z) ((u : P → ℝ) z)
    have hlip' : |halfSqrtEntropyPrimitive n ((v : P → ℝ) z) -
        halfSqrtEntropyPrimitive n ((u : P → ℝ) z)| ≤ L * |(v : P → ℝ) z - (u : P → ℝ) z| :=
      hlip.trans (mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (abs_nonneg _))
    rw [← mul_pow]
    exact sq_le_sq' (by linarith [abs_nonneg (halfSqrtEntropyPrimitive n ((v : P → ℝ) z) -
      halfSqrtEntropyPrimitive n ((u : P → ℝ) z)), mul_nonneg hL.le (abs_nonneg ((v : P → ℝ) z - (u : P → ℝ) z))]) hlip'
  have hle : ‖halfSqrtLp_L2 n v - halfSqrtLp_L2 n u‖ ≤ L * ‖v - u‖ :=
    le_of_sq_le_sq hsq (mul_nonneg hL.le (norm_nonneg _))
  calc
    ‖halfSqrtLp_L2 n v - halfSqrtLp_L2 n u‖ ≤ L * ‖v - u‖ := hle
    _ < L * (ε / L) := mul_lt_mul_of_pos_left huv hL
    _ = ε := mul_div_cancel₀ _ hL.ne'

private lemma norm_L1_eq_integral_abs_prob
    {μ : Measure P} [IsProbabilityMeasure μ] (f : Lp ℝ 1 μ) :
    ‖f‖ = ∫ z, |(f : P → ℝ) z| ∂μ := by
  have hdef := Lp.norm_def f
  have he : eLpNorm (f : P → ℝ) 1 μ = ∫⁻ z, ENNReal.ofReal |(f : P → ℝ) z| ∂μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
    exact lintegral_congr_ae (Eventually.of_forall fun z => Real.eNorm_eq_ofReal_abs ((f : P → ℝ) z))
  have hint : (∫ z, |(f : P → ℝ) z| ∂μ) = (∫⁻ z, ENNReal.ofReal |(f : P → ℝ) z| ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => abs_nonneg _)
      (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
  rw [hdef, he, hint]

private lemma continuous_halfSqrtLp_L1
    {μ : Measure P} [IsProbabilityMeasure μ] (n : ℕ) :
    Continuous (halfSqrtLp_L1 (μ := μ) n) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  let C : ℝ := (1 / 2 : ℝ) * ((n : ℝ) + 2) + 1
  have hC : 0 < C := by positivity
  refine ⟨ε ^ 2 / C, div_pos (sq_pos_of_pos hε) hC, fun {v} huv => ?_⟩
  rw [dist_eq_norm] at huv ⊢
  have hsq : ‖halfSqrtLp_L1 n v - halfSqrtLp_L1 n u‖ ^ 2 ≤ C * ‖v - u‖ := by
    have hm1 := memLp_halfSqrtEntropyPrimitive n v
    have hm2 := memLp_halfSqrtEntropyPrimitive n u
    change ‖hm1.toLp _ - hm2.toLp _‖ ^ 2 ≤ _
    rw [← MemLp.toLp_sub hm1 hm2, norm_toLp_sq_eq_integral_norm_sq,
      norm_L1_eq_integral_abs_prob (v - u), ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (((Lp.memLp (v - u)).integrable le_rfl).abs.const_mul _) ?_
    filter_upwards [Lp.coeFn_sub v u] with z hz
    dsimp only [Pi.sub_apply]
    rw [hz, Pi.sub_apply, Real.norm_eq_abs]
    have hdiff_bd : |halfSqrtEntropyPrimitive n ((v : P → ℝ) z) -
        halfSqrtEntropyPrimitive n ((u : P → ℝ) z)| ≤ Real.sqrt ((n : ℝ) + 2) := by
      have h0v := halfSqrtEntropyPrimitive_nonneg n ((v : P → ℝ) z)
      have h0u := halfSqrtEntropyPrimitive_nonneg n ((u : P → ℝ) z)
      have hbv := halfSqrtEntropyPrimitive_le_const n ((v : P → ℝ) z)
      have hbu := halfSqrtEntropyPrimitive_le_const n ((u : P → ℝ) z)
      rw [abs_le]
      constructor <;> linarith
    have hlip := halfSqrtEntropyPrimitive_lipschitz n ((v : P → ℝ) z) ((u : P → ℝ) z)
    have hprod := mul_le_mul hdiff_bd hlip (abs_nonneg _) (Real.sqrt_nonneg _)
    have hsq_n : Real.sqrt ((n : ℝ) + 2) * (((1 / 2 : ℝ) * Real.sqrt ((n : ℝ) + 2)) *
        |(v : P → ℝ) z - (u : P → ℝ) z|) =
        ((1 / 2 : ℝ) * ((n : ℝ) + 2)) * |(v : P → ℝ) z - (u : P → ℝ) z| := by
      calc Real.sqrt ((n : ℝ) + 2) * (((1 / 2 : ℝ) * Real.sqrt ((n : ℝ) + 2)) *
            |(v : P → ℝ) z - (u : P → ℝ) z|)
          = (1 / 2 : ℝ) * (Real.sqrt ((n : ℝ) + 2) * Real.sqrt ((n : ℝ) + 2)) *
              |(v : P → ℝ) z - (u : P → ℝ) z| := by ring
        _ = ((1 / 2 : ℝ) * ((n : ℝ) + 2)) * |(v : P → ℝ) z - (u : P → ℝ) z| := by
              rw [Real.mul_self_sqrt (by positivity)]
    rw [sq, ← mul_assoc] at *
    calc
      |halfSqrtEntropyPrimitive n ((v : P → ℝ) z) - halfSqrtEntropyPrimitive n ((u : P → ℝ) z)| *
          |halfSqrtEntropyPrimitive n ((v : P → ℝ) z) - halfSqrtEntropyPrimitive n ((u : P → ℝ) z)|
        ≤ ((1 / 2 : ℝ) * ((n : ℝ) + 2)) * |(v : P → ℝ) z - (u : P → ℝ) z| := hprod.trans_eq hsq_n
      _ ≤ C * |(v : P → ℝ) z - (u : P → ℝ) z| :=
          mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (abs_nonneg _)
  have hlt : ‖halfSqrtLp_L1 n v - halfSqrtLp_L1 n u‖ ^ 2 < ε ^ 2 := by
    calc
      ‖halfSqrtLp_L1 n v - halfSqrtLp_L1 n u‖ ^ 2 ≤ C * ‖v - u‖ := hsq
      _ < C * (ε ^ 2 / C) := mul_lt_mul_of_pos_left huv hC
      _ = ε ^ 2 := mul_div_cancel₀ _ hC.ne'
  nlinarith [norm_nonneg (halfSqrtLp_L1 n v - halfSqrtLp_L1 n u)]

private lemma integrable_entropyTruncation_Lp
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : Measure P} [IsFiniteMeasure μ] (n : ℕ) (u : Lp ℝ p μ) :
    Integrable (fun z => entropyTruncation n ((u : P → ℝ) z)) μ := by
  obtain ⟨L, hL⟩ := entropyTruncation_exists_lipschitzWith n
  have hlin : ∀ r : ℝ, |entropyTruncation n r| ≤ (L : ℝ) * |r| + |entropyTruncation n 0| := fun r => by
    have h1 := hL.dist_le_mul r 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
    linarith [abs_sub_abs_le_abs_sub (entropyTruncation n r) (entropyTruncation n 0)]
  have hu1 : Integrable (fun z => (u : P → ℝ) z) μ := (Lp.memLp u).integrable Fact.out
  refine ((hu1.abs.const_mul (L : ℝ)).add (integrable_const |entropyTruncation n 0|)).mono'
    ((entropyTruncation_contDiff n).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact hlin _

private lemma integral_abs_sub_le_norm_L2_prob
    {μ : Measure P} [IsProbabilityMeasure μ] (u v : Lp ℝ 2 μ) :
    (∫ z, |(u : P → ℝ) z - (v : P → ℝ) z| ∂μ) ≤ ‖u - v‖ := by
  let w : Lp ℝ 2 μ := u - v
  have hL1_w : (∫ z, |(u : P → ℝ) z - (v : P → ℝ) z| ∂μ) = ∫ z, |(w : P → ℝ) z| ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u v] with z hz
    dsimp only [w]
    rw [hz, Pi.sub_apply]
  let habs_mem : MemLp (fun z => ‖(w : P → ℝ) z‖) 2 μ := (Lp.memLp w).norm
  let abs_w : Lp ℝ 2 μ := habs_mem.toLp _
  let hone_mem : MemLp (fun _ : P => (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  let one_L2 : Lp ℝ 2 μ := hone_mem.toLp _
  have hone_norm : ‖one_L2‖ = 1 := by
    have hsq : ‖one_L2‖ ^ 2 = 1 := by
      rw [norm_toLp_sq_eq_integral_sq]
      simp only [one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one]
    nlinarith [norm_nonneg one_L2]
  have habs_norm : ‖abs_w‖ = ‖w‖ := by
    have hsq : ‖abs_w‖ ^ 2 = ‖w‖ ^ 2 := by
      have hw_lp : w = (Lp.memLp w).toLp (w : P → ℝ) := (Lp.toLp_coeFn w (Lp.memLp w)).symm
      rw [norm_toLp_sq_eq_integral_sq]
      conv_rhs => rw [hw_lp, norm_toLp_sq_eq_integral_sq]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg abs_w, norm_nonneg w]
  have hint_eq : (∫ z, |(w : P → ℝ) z| ∂μ) = inner ℝ abs_w one_L2 := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [habs_mem.coeFn_toLp, hone_mem.coeFn_toLp] with z h0 h1
    dsimp only [abs_w, one_L2]
    rw [h0, h1, RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs]
  rw [hL1_w, hint_eq, ← habs_norm]
  calc
    inner ℝ abs_w one_L2 ≤ ‖abs_w‖ * ‖one_L2‖ := real_inner_le_norm _ _
    _ = ‖abs_w‖ := by rw [hone_norm, mul_one]

private lemma continuous_integral_entropyTruncation_L2
    {μ : Measure P} [IsProbabilityMeasure μ] (n : ℕ) :
    Continuous (fun u : Lp ℝ 2 μ => ∫ z, entropyTruncation n ((u : P → ℝ) z) ∂μ) := by
  obtain ⟨L, hL⟩ := entropyTruncation_exists_lipschitzWith n
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / ((L : ℝ) + 1), div_pos hε (by positivity), fun {v} huv => ?_⟩
  rw [Real.dist_eq, ← integral_sub (integrable_entropyTruncation_Lp n v) (integrable_entropyTruncation_Lp n u)]
  have hbd : |∫ z, entropyTruncation n ((v : P → ℝ) z) - entropyTruncation n ((u : P → ℝ) z) ∂μ| ≤
      ((L : ℝ) + 1) * ‖v - u‖ := by
    have hdom_int : Integrable (fun z => (L : ℝ) * |(v : P → ℝ) z - (u : P → ℝ) z|) μ := by
      refine (((Lp.memLp (v - u)).integrable (by norm_num)).norm.const_mul (L : ℝ)).congr ?_
      filter_upwards [Lp.coeFn_sub v u] with z hz
      rw [hz, Pi.sub_apply, Real.norm_eq_abs]
    calc
      |∫ z, entropyTruncation n ((v : P → ℝ) z) - entropyTruncation n ((u : P → ℝ) z) ∂μ|
        ≤ ∫ z, |entropyTruncation n ((v : P → ℝ) z) - entropyTruncation n ((u : P → ℝ) z)| ∂μ := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun z => entropyTruncation n ((v : P → ℝ) z) - entropyTruncation n ((u : P → ℝ) z))
      _ ≤ ∫ z, (L : ℝ) * |(v : P → ℝ) z - (u : P → ℝ) z| ∂μ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              hdom_int (Eventually.of_forall fun z => ?_)
            simpa only [Real.dist_eq] using hL.dist_le_mul ((v : P → ℝ) z) ((u : P → ℝ) z)
      _ = (L : ℝ) * ∫ z, |(v : P → ℝ) z - (u : P → ℝ) z| ∂μ := integral_const_mul _ _
      _ ≤ (L : ℝ) * ‖v - u‖ := mul_le_mul_of_nonneg_left (integral_abs_sub_le_norm_L2_prob v u) L.2
      _ ≤ ((L : ℝ) + 1) * ‖v - u‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  rw [dist_eq_norm] at huv
  calc
    |∫ z, entropyTruncation n ((v : P → ℝ) z) - entropyTruncation n ((u : P → ℝ) z) ∂μ|
      ≤ ((L : ℝ) + 1) * ‖v - u‖ := hbd
    _ < ((L : ℝ) + 1) * (ε / ((L : ℝ) + 1)) := mul_lt_mul_of_pos_left huv (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

private lemma continuous_integral_entropyTruncation_L1
    {μ : Measure P} [IsProbabilityMeasure μ] (n : ℕ) :
    Continuous (fun u : Lp ℝ 1 μ => ∫ z, entropyTruncation n ((u : P → ℝ) z) ∂μ) := by
  obtain ⟨L, hL⟩ := entropyTruncation_exists_lipschitzWith n
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / ((L : ℝ) + 1), div_pos hε (by positivity), fun {v} huv => ?_⟩
  rw [Real.dist_eq, ← integral_sub (integrable_entropyTruncation_Lp n v) (integrable_entropyTruncation_Lp n u)]
  have hL1 : (∫ z, |(v : P → ℝ) z - (u : P → ℝ) z| ∂μ) = ‖v - u‖ := by
    rw [norm_L1_eq_integral_abs_prob (v - u)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub v u] with z hz
    rw [hz, Pi.sub_apply]
  have hbd : |∫ z, entropyTruncation n ((v : P → ℝ) z) - entropyTruncation n ((u : P → ℝ) z) ∂μ| ≤
      ((L : ℝ) + 1) * ‖v - u‖ := by
    have hdom_int : Integrable (fun z => (L : ℝ) * |(v : P → ℝ) z - (u : P → ℝ) z|) μ := by
      refine (((Lp.memLp (v - u)).integrable le_rfl).norm.const_mul (L : ℝ)).congr ?_
      filter_upwards [Lp.coeFn_sub v u] with z hz
      rw [hz, Pi.sub_apply, Real.norm_eq_abs]
    calc
      |∫ z, entropyTruncation n ((v : P → ℝ) z) - entropyTruncation n ((u : P → ℝ) z) ∂μ|
        ≤ ∫ z, |entropyTruncation n ((v : P → ℝ) z) - entropyTruncation n ((u : P → ℝ) z)| ∂μ := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun z => entropyTruncation n ((v : P → ℝ) z) - entropyTruncation n ((u : P → ℝ) z))
      _ ≤ ∫ z, (L : ℝ) * |(v : P → ℝ) z - (u : P → ℝ) z| ∂μ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              hdom_int (Eventually.of_forall fun z => ?_)
            simpa only [Real.dist_eq] using hL.dist_le_mul ((v : P → ℝ) z) ((u : P → ℝ) z)
      _ = (L : ℝ) * ∫ z, |(v : P → ℝ) z - (u : P → ℝ) z| ∂μ := integral_const_mul _ _
      _ = (L : ℝ) * ‖v - u‖ := by rw [hL1]
      _ ≤ ((L : ℝ) + 1) * ‖v - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  rw [dist_eq_norm] at huv
  calc
    |∫ z, entropyTruncation n ((v : P → ℝ) z) - entropyTruncation n ((u : P → ℝ) z) ∂μ|
      ≤ ((L : ℝ) + 1) * ‖v - u‖ := hbd
    _ < ((L : ℝ) + 1) * (ε / ((L : ℝ) + 1)) := mul_lt_mul_of_pos_left huv (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

private lemma ennreal_mul_liminf_le
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : ℕ → ℝ≥0∞) :
    c * liminf f atTop ≤ liminf (fun n => c * f n) atTop := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨b, hb1, hb2⟩ := exists_between hlt
  have hdiv : b / c < liminf f atTop := ENNReal.div_lt_of_lt_mul (hb2.trans_eq (mul_comm c _))
  have hev : ∀ᶠ n in atTop, b / c < f n := eventually_lt_of_lt_liminf hdiv
  have hle : b ≤ liminf (fun n => c * f n) atTop := by
    refine Filter.le_liminf_of_le isCobounded_ge_of_top ?_
    filter_upwards [hev] with n hn
    calc b = c * (b / c) := (ENNReal.mul_div_cancel hc0 hc).symm
      _ ≤ c * f n := mul_le_mul_of_nonneg_left hn.le zero_le
  exact hb1.not_ge hle

private lemma ennreal_tendsto_add_liminf_le
    {a : ℝ≥0∞} {c f : ℕ → ℝ≥0∞} (hc : Tendsto c atTop (𝓝 a)) :
    a + liminf f atTop ≤ liminf (fun n => c n + f n) atTop := by
  by_cases ha : a = ⊤
  · subst ha
    simp only [top_add]
    have hle : liminf c atTop ≤ liminf (fun n => c n + f n) atTop :=
      liminf_le_liminf (Eventually.of_forall fun n => le_self_add)
    rw [hc.liminf_eq] at hle
    exact le_top.trans hle
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨b, hb1, hb2⟩ := exists_between hlt
  have hb_ne_top : b ≠ ⊤ := hb2.trans_le le_top |>.ne
  rcases lt_or_ge b a with hba | hab
  · have hev : ∀ᶠ n in atTop, b < c n := hc (Ioi_mem_nhds hba)
    have hle : b ≤ liminf (fun n => c n + f n) atTop :=
      Filter.le_liminf_of_le isCobounded_ge_of_top
        (hev.mono fun _ hn => hn.le.trans le_self_add)
    exact hb1.not_ge hle
  · have hsub : b - a < liminf f atTop := by
      refine lt_of_not_ge fun hle => hb2.not_ge ?_
      calc a + liminf f atTop ≤ a + (b - a) := add_le_add le_rfl hle
        _ = b := add_tsub_cancel_of_le hab
    obtain ⟨d', hd1, hd2⟩ := exists_between hsub
    let d : ℝ≥0∞ := min d' ((b - a) + 1)
    have hd_sub : b - a < d := lt_min hd1 (ENNReal.lt_add_right (ENNReal.sub_ne_top hb_ne_top) one_ne_zero)
    have hd_lim : d < liminf f atTop := (min_le_left _ _).trans_lt hd2
    have hbad : b < a + d := by
      rw [← add_tsub_cancel_of_le hab]
      exact ENNReal.add_lt_add_left ha hd_sub
    have hev_c : ∀ᶠ n in atTop, b < c n + d :=
      (hc.add tendsto_const_nhds) (Ioi_mem_nhds hbad)
    have hev_f : ∀ᶠ n in atTop, d < f n := eventually_lt_of_lt_liminf hd_lim
    have hev_sum : ∀ᶠ n in atTop, b ≤ c n + f n := by
      filter_upwards [hev_c, hev_f] with n hcn hfn
      exact hcn.le.trans (add_le_add le_rfl hfn.le)
    exact hb1.not_ge (Filter.le_liminf_of_le isCobounded_ge_of_top hev_sum)

private lemma weakGradientEnergy_gibbs_le_liminf
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {u : ℕ → Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))}
    {u₀ : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))}
    (hconv : Tendsto u atTop (𝓝 u₀)) :
    weakGradientEnergy ((gibbsMeasure volume U hZ).prod (stdGaussian V))
        (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V) (u₀ : P → ℝ) ≤
      liminf (fun n => weakGradientEnergy ((gibbsMeasure volume U hZ).prod (stdGaussian V))
        (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V) (u n : P → ℝ)) atTop := by
  let w : P → ℝ := fun z =>
    (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
  have hw : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hw0 : ∀ z, 0 < w z := gibbs_phase_density_pos U hZ
  have hμ_eq : (gibbsMeasure volume U hZ).prod (stdGaussian V) =
      volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hhelper :
      ∀ {ν : Measure P} (hν_eq : ν = volume.withDensity (fun z => ENNReal.ofReal (w z)))
        (hν_ac : ν ≪ volume) {q : ℕ → Lp ℝ 2 ν} {q₀ : Lp ℝ 2 ν},
        Tendsto q atTop (𝓝 q₀) →
        weakGradientEnergy ν hν_ac (ContinuousLinearMap.inr ℝ V V) (q₀ : P → ℝ) ≤
          liminf (fun n => weakGradientEnergy ν hν_ac (ContinuousLinearMap.inr ℝ V V) (q n : P → ℝ))
            atTop := by
    intro ν hν_eq hν_ac q q₀ hq_conv
    subst hν_eq
    have hlsc := lowerSemicontinuous_weakGradientEnergy_withDensity_pos hw hw0
      (ContinuousLinearMap.inr ℝ V V)
    refine le_of_not_gt fun hlt => ?_
    obtain ⟨b, hb1, hb2⟩ := exists_between hlt
    have hev : ∀ᶠ n in atTop, b < weakGradientEnergy
        (volume.withDensity (fun z => ENNReal.ofReal (w z)))
        (withDensity_absolutelyContinuous volume _)
        (ContinuousLinearMap.inr ℝ V V) (q n : P → ℝ) :=
      hq_conv.eventually (hlsc q₀ b hb2)
    have hle : b ≤ liminf (fun n => weakGradientEnergy
        (volume.withDensity (fun z => ENNReal.ofReal (w z)))
        (withDensity_absolutelyContinuous volume _)
        (ContinuousLinearMap.inr ℝ V V) (q n : P → ℝ)) atTop :=
      Filter.le_liminf_of_le isCobounded_ge_of_top
        (hev.mono fun _ h => h.le)
    exact hb1.not_ge hle
  exact hhelper hμ_eq (gibbs_prod_ac_volume U hZ) hconv

private lemma measurable_weakGradientEnergy_gibbs
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (u : X → Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) (hu : Continuous u) :
    Measurable (fun x => weakGradientEnergy ((gibbsMeasure volume U hZ).prod (stdGaussian V))
      (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V) (u x : P → ℝ)) := by
  let w : P → ℝ := fun z =>
    (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
  have hw : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hw0 : ∀ z, 0 < w z := gibbs_phase_density_pos U hZ
  have hμ_eq : (gibbsMeasure volume U hZ).prod (stdGaussian V) =
      volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hhelper :
      ∀ {ν : Measure P} (hν_eq : ν = volume.withDensity (fun z => ENNReal.ofReal (w z)))
        (hν_ac : ν ≪ volume) (q : X → Lp ℝ 2 ν) (hq : Continuous q),
        Measurable (fun x => weakGradientEnergy ν hν_ac (ContinuousLinearMap.inr ℝ V V)
          (q x : P → ℝ)) := by
    intro ν hν_eq hν_ac q hq
    subst hν_eq
    let _m : MeasurableSpace (Lp ℝ 2 (volume.withDensity (fun z => ENNReal.ofReal (w z)))) :=
      borel _
    have _b : BorelSpace (Lp ℝ 2 (volume.withDensity (fun z => ENNReal.ofReal (w z)))) := ⟨rfl⟩
    exact (measurable_weakGradientEnergy_withDensity_pos hw hw0
      (ContinuousLinearMap.inr ℝ V V)).comp hq.measurable
  exact hhelper hμ_eq (gibbs_prod_ac_volume U hZ) u hu

private lemma hasWeakGradientAlong_of_tendsto_gibbs
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {u : ℕ → Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))}
    {u₀ : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))}
    {G : ℕ → Lp V 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))}
    {G₀ : Lp V 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))}
    (hweak : ∀ n, HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
      (u n : P → ℝ) (G n : P → V))
    (hu : Tendsto u atTop (𝓝 u₀))
    (hG : Tendsto G atTop (𝓝 G₀)) :
    HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
      (u₀ : P → ℝ) (G₀ : P → V) := by
  let w : P → ℝ := fun z =>
    (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
  have hw : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hw0 : ∀ z, 0 < w z := gibbs_phase_density_pos U hZ
  have hμ_eq : (gibbsMeasure volume U hZ).prod (stdGaussian V) =
      volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hhelper :
      ∀ {ν : Measure P} (hν_eq : ν = volume.withDensity (fun z => ENNReal.ofReal (w z)))
        {q : ℕ → Lp ℝ 2 ν} {q₀ : Lp ℝ 2 ν}
        {F : ℕ → Lp V 2 ν} {F₀ : Lp V 2 ν},
        (∀ n, HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
          (q n : P → ℝ) (F n : P → V)) →
        Tendsto q atTop (𝓝 q₀) →
        Tendsto F atTop (𝓝 F₀) →
        HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
          (q₀ : P → ℝ) (F₀ : P → V) := by
    intro ν hν_eq q q₀ F F₀ hwk hq hF
    subst hν_eq
    refine hasWeakGradientAlong_of_tendsto_weightedL2 hw hw0 hwk hq fun a => ?_
    exact hF.inner (tendsto_const_nhds (x := a))
  exact hhelper hμ_eq hweak hu hG

private lemma halfSqrtEntropyPrimitive_comp_weakGrad_smooth
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (n : ℕ) {φ : P → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let u := (hφ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ) hφ_supp).toLp φ
    let hv : MemLp (phaseVelGrad φ) 2 μ := by
      have hc := continuous_phaseVelGrad' (hφ.of_le (by norm_num))
      have hs : HasCompactSupport (phaseVelGrad φ) := by
        refine HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact fun z hz => ?_
        by_contra hnot
        have hev : φ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
        have h0 : phaseVelGrad φ z = 0 := by
          apply ext_inner_right ℝ
          intro w
          rw [inner_phaseVelGrad' (hφ.differentiable (by norm_num) z) w, hev.fderiv_eq,
            fderiv_const_apply, zero_apply, inner_zero_left]
        exact hz h0
      exact hc.memLp_of_hasCompactSupport (p := 2) (μ := μ) hs
    HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
      ((halfSqrtLp_L2 (μ := μ) n u : Lp ℝ 2 μ) : P → ℝ)
      ((memLp_smul_bounded_of_memLp
        (continuous_const.mul (sqrtEntropyCurvature_continuous n) :
          Continuous fun r => (1 / 2 : ℝ) * sqrtEntropyCurvature n r)
        (C := (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) + 2))
        (fun r => by
          change |(1 / 2 : ℝ) * sqrtEntropyCurvature n r| ≤ (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) + 2)
          rw [abs_of_nonneg (mul_nonneg (by positivity) (sqrtEntropyCurvature_nonneg n r))]
          exact mul_le_mul_of_nonneg_left (sqrtEntropyCurvature_le n r) (by positivity))
        u (hv.toLp (phaseVelGrad φ))).toLp _ : P → V) := by
  intro μ u hv
  have hback : volume ≪ μ := volume_ac_gibbs_prod U hU hZ
  let ψφ : P → ℝ := fun z => halfSqrtEntropyPrimitive n (φ z)
  let Gφ : P → V := fun z => ((1 / 2 : ℝ) * sqrtEntropyCurvature n (φ z)) • phaseVelGrad φ z
  have hψφ_cd : ContDiff ℝ 1 ψφ :=
    (halfSqrtEntropyPrimitive_contDiff_one n).comp (hφ.of_le (by norm_num))
  have hGφ_cont : Continuous Gφ :=
    (continuous_const.mul ((sqrtEntropyCurvature_continuous n).comp hφ.continuous)).smul
      (continuous_phaseVelGrad' (hφ.of_le (by norm_num)))
  have hweak_raw : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V) ψφ Gφ := by
    refine hasWeakGradientAlong_of_contDiff hψφ_cd hGφ_cont fun z w => ?_
    have hc := (halfSqrtEntropyPrimitive_hasDerivAt n (φ z)).comp_hasFDerivAt z
      ((hφ.differentiable (by norm_num) z).hasFDerivAt)
    change HasFDerivAt ψφ ((1 / 2 * sqrtEntropyCurvature n (φ z)) • fderiv ℝ φ z) z at hc
    change fderiv ℝ ψφ z ((0 : V), w) = ⟪Gφ z, w⟫
    rw [hc.fderiv, smul_apply, smul_eq_mul, inner_smul_left, conj_trivial,
      inner_phaseVelGrad' (hφ.differentiable (by norm_num) z) w]
  have hu_ae : (u : P → ℝ) =ᵐ[volume] φ :=
    hback.ae_le (hφ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ) hφ_supp).coeFn_toLp
  have hG_ae : (hv.toLp (phaseVelGrad φ) : P → V) =ᵐ[volume] phaseVelGrad φ :=
    hback.ae_le hv.coeFn_toLp
  have h1_ae : (halfSqrtLp_L2 (μ := μ) n u : P → ℝ) =ᵐ[volume] ψφ := by
    have hcoe : (halfSqrtLp_L2 (μ := μ) n u : P → ℝ) =ᵐ[volume]
        fun z => halfSqrtEntropyPrimitive n ((u : P → ℝ) z) :=
      hback.ae_le (memLp_halfSqrtEntropyPrimitive n u).coeFn_toLp
    filter_upwards [hcoe, hu_ae] with z h0 h1
    rw [h0, h1]
  have h2_ae :
      ((memLp_smul_bounded_of_memLp
        (continuous_const.mul (sqrtEntropyCurvature_continuous n) :
          Continuous fun r => (1 / 2 : ℝ) * sqrtEntropyCurvature n r)
        (C := (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) + 2))
        (fun r => by
          change |(1 / 2 : ℝ) * sqrtEntropyCurvature n r| ≤ (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) + 2)
          rw [abs_of_nonneg (mul_nonneg (by positivity) (sqrtEntropyCurvature_nonneg n r))]
          exact mul_le_mul_of_nonneg_left (sqrtEntropyCurvature_le n r) (by positivity))
        u (hv.toLp (phaseVelGrad φ))).toLp _ : P → V) =ᵐ[volume] Gφ := by
    have hcoe := hback.ae_le (memLp_smul_bounded_of_memLp
      (continuous_const.mul (sqrtEntropyCurvature_continuous n) :
        Continuous fun r => (1 / 2 : ℝ) * sqrtEntropyCurvature n r)
      (C := (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) + 2))
      (fun r => by
        change |(1 / 2 : ℝ) * sqrtEntropyCurvature n r| ≤ (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) + 2)
        rw [abs_of_nonneg (mul_nonneg (by positivity) (sqrtEntropyCurvature_nonneg n r))]
        exact mul_le_mul_of_nonneg_left (sqrtEntropyCurvature_le n r) (by positivity))
      u (hv.toLp (phaseVelGrad φ))).coeFn_toLp
    filter_upwards [hcoe, hu_ae, hG_ae] with z h0 h1 h2
    rw [h0]
    dsimp only [Gφ]
    rw [h1, h2]
    rfl
  exact hweak_raw.congr_ae
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using h1_ae.symm)
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using h2_ae.symm)

private lemma resolvent_entropy_dissipation_and_weakGrad
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    {γ : ℝ} (hγ : 0 < γ) {lam : ℝ} (hlam : 0 < lam)
    (n : ℕ) (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let u := lam • langevinDensityResolvent U hU hZ hK γ hγ.le lam hlam f
    let G := lam • langevinDensityResolventVelGrad U hU hZ hK hγ lam hlam f
    HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
        (fun z => halfSqrtEntropyPrimitive n ((u : P → ℝ) z))
        (fun z => ((1 / 2 : ℝ) * sqrtEntropyCurvature n ((u : P → ℝ) z)) • (G : P → V) z) ∧
      (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
        (ContinuousLinearMap.inr ℝ V V)
        (fun z => halfSqrtEntropyPrimitive n ((u : P → ℝ) z)) =
        ENNReal.ofReal (∫ z, entropyCurvature n ((u : P → ℝ) z) * ‖(G : P → V) z‖ ^ 2 ∂μ) ∧
      (∫ z, entropyTruncation n ((u : P → ℝ) z) ∂μ) +
          (γ / lam) * (∫ z, entropyCurvature n ((u : P → ℝ) z) * ‖(G : P → V) z‖ ^ 2 ∂μ) ≤
        ∫ z, entropyTruncation n ((f : P → ℝ) z) ∂μ := by
  intro μ u G
  have hμ_ac : μ ≪ volume := gibbs_prod_ac_volume U hZ
  have hback : volume ≪ μ := volume_ac_gibbs_prod U hU hZ
  have hchoose (k : ℕ) : ∃ φ : P → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∃ hmem : MemLp (fun z => lam * φ z - langevinDensityGen U γ φ z) 2 μ,
        ‖hmem.toLp _ - lam • f‖ < 1 / ((k : ℝ) + 1) :=
    dense_range_sub_langevinDensityGen U hU hZ hK γ hγ.le lam hlam (lam • f) (by positivity)
  choose φ hφ_cd hφ_supp hmem hg_dist using hchoose
  let g_k : ℕ → Lp ℝ 2 μ := fun k => (hmem k).toLp _
  have hg_tend : Tendsto g_k atTop (𝓝 (lam • f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => (hg_dist k).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hf_k_tend : Tendsto (fun k => lam⁻¹ • g_k k) atTop (𝓝 f) := by
    have h1 := tendsto_const_nhds (x := lam⁻¹) |>.smul hg_tend
    simpa only [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul] using h1
  let R := langevinDensityResolvent U hU hZ hK γ hγ.le lam hlam
  let GV := langevinDensityResolventVelGrad U hU hZ hK hγ lam hlam
  let φ_mem (k : ℕ) : MemLp (φ k) 2 μ :=
    ((hφ_cd k).continuous).memLp_of_hasCompactSupport (p := 2) (μ := μ) (hφ_supp k)
  let φ_lp (k : ℕ) : Lp ℝ 2 μ := (φ_mem k).toLp (φ k)
  let hv_mem (k : ℕ) : MemLp (phaseVelGrad (φ k)) 2 μ := by
    have hc := continuous_phaseVelGrad' ((hφ_cd k).of_le (by norm_num))
    have hs : HasCompactSupport (phaseVelGrad (φ k)) := by
      refine HasCompactSupport.of_support_subset_isCompact (hφ_supp k).isCompact fun z hz => ?_
      by_contra hnot
      have hev : φ k =ᶠ[𝓝 z] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
      have h0 : phaseVelGrad (φ k) z = 0 := by
        apply ext_inner_right ℝ
        intro w
        rw [inner_phaseVelGrad' ((hφ_cd k).differentiable (by simp) z) w, hev.fderiv_eq,
          fderiv_const_apply, zero_apply, inner_zero_left]
      exact hz h0
    exact hc.memLp_of_hasCompactSupport (p := 2) (μ := μ) hs
  let Gφ_lp (k : ℕ) : Lp V 2 μ := (hv_mem k).toLp (phaseVelGrad (φ k))
  have hφ_eq (k : ℕ) : R (g_k k) = φ_lp k :=
    langevinDensityResolvent_apply_core U hU hZ hK γ hγ.le lam hlam
      (hφ_cd k) (hφ_supp k) (hmem k) (φ_mem k)
  have hGφ_eq (k : ℕ) : GV (g_k k) = Gφ_lp k :=
    langevinDensityResolventVelGrad_apply_core U hU hZ hK hγ lam hlam
      (hφ_cd k) (hφ_supp k) (hmem k) (hv_mem k)
  have hu_tend : Tendsto φ_lp atTop (𝓝 u) := by
    have hR_tend := R.continuous.tendsto (lam • f) |>.comp hg_tend
    change Tendsto (fun k => R (g_k k)) atTop (𝓝 (R (lam • f))) at hR_tend
    rw [map_smul] at hR_tend
    exact hR_tend.congr fun k => hφ_eq k
  have hG_tend : Tendsto Gφ_lp atTop (𝓝 G) := by
    have hGV_tend := GV.continuous.tendsto (lam • f) |>.comp hg_tend
    change Tendsto (fun k => GV (g_k k)) atTop (𝓝 (GV (lam • f))) at hGV_tend
    rw [map_smul] at hGV_tend
    exact hGV_tend.congr fun k => hGφ_eq k
  let a_half : ℝ → ℝ := fun r => (1 / 2 : ℝ) * sqrtEntropyCurvature n r
  have ha_half_cont : Continuous a_half := continuous_const.mul (sqrtEntropyCurvature_continuous n)
  let C_half : ℝ := (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) + 2)
  have ha_half_bd : ∀ r, |a_half r| ≤ C_half := fun r => by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (sqrtEntropyCurvature_nonneg n r))]
    exact mul_le_mul_of_nonneg_left (sqrtEntropyCurvature_le n r) (by positivity)
  have hhalf_tend : Tendsto (fun k => halfSqrtLp_L2 (μ := μ) n (φ_lp k)) atTop
      (𝓝 (halfSqrtLp_L2 (μ := μ) n u)) :=
    (continuous_halfSqrtLp_L2 (μ := μ) n).continuousAt.tendsto.comp hu_tend
  have hsmul_half_tend := tendsto_L2_smul_of_tendsto_L2 hu_tend hG_tend ha_half_cont ha_half_bd
  have hweak_lp :
      HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
        ((halfSqrtLp_L2 (μ := μ) n u : Lp ℝ 2 μ) : P → ℝ)
        ((memLp_smul_bounded_of_memLp ha_half_cont ha_half_bd u G).toLp _ : P → V) := by
    refine hasWeakGradientAlong_of_tendsto_gibbs U hU hZ ?_ hhalf_tend hsmul_half_tend
    intro k
    exact halfSqrtEntropyPrimitive_comp_weakGrad_smooth U hU hZ n ((hφ_cd k).of_le (by norm_num))
      (hφ_supp k)
  have hweak_raw :
      HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
        (fun z => halfSqrtEntropyPrimitive n ((u : P → ℝ) z))
        (fun z => ((1 / 2 : ℝ) * sqrtEntropyCurvature n ((u : P → ℝ) z)) • (G : P → V) z) := by
    refine hweak_lp.congr_ae ?_ ?_
    · rw [Opens.coe_top, Measure.restrict_univ]
      exact hback.ae_le (memLp_halfSqrtEntropyPrimitive n u).coeFn_toLp
    · rw [Opens.coe_top, Measure.restrict_univ]
      exact hback.ae_le (memLp_smul_bounded_of_memLp ha_half_cont ha_half_bd u G).coeFn_toLp
  let a_full : ℝ → ℝ := sqrtEntropyCurvature n
  have ha_full_cont : Continuous a_full := sqrtEntropyCurvature_continuous n
  let C_full : ℝ := Real.sqrt ((n : ℝ) + 2)
  have ha_full_bd : ∀ r, |a_full r| ≤ C_full := fun r => by
    rw [abs_of_nonneg (sqrtEntropyCurvature_nonneg n r)]
    exact sqrtEntropyCurvature_le n r
  have hcurv_norm_sq : ∀ (q : Lp ℝ 2 μ) (F : Lp V 2 μ),
      ‖(memLp_smul_bounded_of_memLp ha_full_cont ha_full_bd q F).toLp
          (fun z => a_full ((q : P → ℝ) z) • (F : P → V) z)‖ ^ 2 =
        ∫ z, entropyCurvature n ((q : P → ℝ) z) * ‖(F : P → V) z‖ ^ 2 ∂μ := by
    intro q F
    rw [norm_toLp_V_sq_eq_integral_sq]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [a_full, sqrtEntropyCurvature]
    rw [Real.sq_sqrt (entropyCurvature_nonneg n _)]
  have henergy :
      (4 : ℝ≥0∞) * weakGradientEnergy μ hμ_ac (ContinuousLinearMap.inr ℝ V V)
          (fun z => halfSqrtEntropyPrimitive n ((u : P → ℝ) z)) =
        ENNReal.ofReal (∫ z, entropyCurvature n ((u : P → ℝ) z) * ‖(G : P → V) z‖ ^ 2 ∂μ) := by
    rw [weakGradientEnergy_eq_lintegral μ hμ_ac hweak_raw]
    have hpt (z : P) : ENNReal.ofReal (‖(((1 / 2 : ℝ) * sqrtEntropyCurvature n ((u : P → ℝ) z)) •
        (G : P → V) z)‖ ^ 2) =
        ENNReal.ofReal (1 / 4 : ℝ) *
          ENNReal.ofReal (entropyCurvature n ((u : P → ℝ) z) * ‖(G : P → V) z‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
      dsimp only [sqrtEntropyCurvature]
      rw [Real.sq_sqrt (entropyCurvature_nonneg n _)]
      have h14 : ((1 / 2 : ℝ) ^ 2 * entropyCurvature n ((u : P → ℝ) z) * ‖(G : P → V) z‖ ^ 2) =
          (1 / 4 : ℝ) * (entropyCurvature n ((u : P → ℝ) z) * ‖(G : P → V) z‖ ^ 2) := by ring
      rw [h14, ENNReal.ofReal_mul (by positivity)]
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [← mul_assoc, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4),
      show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, ENNReal.ofReal_one, one_mul]
    have hint_ec : Integrable (fun z => entropyCurvature n ((u : P → ℝ) z) * ‖(G : P → V) z‖ ^ 2) μ := by
      have hi := (memLp_smul_bounded_of_memLp ha_full_cont ha_full_bd u G).norm.integrable_sq
      refine hi.congr (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp only [a_full, sqrtEntropyCurvature]
      rw [Real.sq_sqrt (entropyCurvature_nonneg n _)]
    exact (ofReal_integral_eq_lintegral_ofReal hint_ec
      (Eventually.of_forall fun z => mul_nonneg (entropyCurvature_nonneg n _) (sq_nonneg _))).symm
  have hk_ineq (k : ℕ) :
      (∫ z, entropyTruncation n ((φ_lp k : P → ℝ) z) ∂μ) +
          (γ / lam) * (∫ z, entropyCurvature n ((φ_lp k : P → ℝ) z) * ‖(Gφ_lp k : P → V) z‖ ^ 2 ∂μ) ≤
        ∫ z, entropyTruncation n (((lam⁻¹ • g_k k : Lp ℝ 2 μ) : P → ℝ) z) ∂μ := by
    obtain ⟨hgen_int, hcurv_int, hgen_eq⟩ := integral_langevinDensityGen_mul_deriv_comp U hU hZ γ
      ((hφ_cd k).of_le (by norm_num)) (hφ_supp k) ((entropyTruncation_contDiff n).of_le (by norm_num))
    have hpt_conv : ∀ᵐ z ∂μ,
        entropyTruncation n ((φ_lp k : P → ℝ) z) -
          lam⁻¹ * (langevinDensityGen U γ (φ k) z * deriv (entropyTruncation n) (φ k z)) ≤
          entropyTruncation n (((lam⁻¹ • g_k k : Lp ℝ 2 μ) : P → ℝ) z) := by
      filter_upwards [(φ_mem k).coeFn_toLp, Lp.coeFn_smul lam⁻¹ (g_k k), (hmem k).coeFn_toLp] with
        z hφ_z hsm_z hg_z
      rw [hφ_z, hsm_z, Pi.smul_apply, smul_eq_mul, hg_z]
      have hconv := entropyTruncation_convex_ineq n (φ k z)
        (lam⁻¹ * (lam * φ k z - langevinDensityGen U γ (φ k) z))
      have hdiff : lam⁻¹ * (lam * φ k z - langevinDensityGen U γ (φ k) z) - φ k z =
          -(lam⁻¹ * langevinDensityGen U γ (φ k) z) := by
        field_simp [hlam.ne']
        ring
      rw [hdiff] at hconv
      linarith
    have h_ae_curv :
        (fun z => entropyCurvature n ((φ_lp k : P → ℝ) z) * ‖(Gφ_lp k : P → V) z‖ ^ 2) =ᵐ[μ]
          fun z => deriv (deriv (entropyTruncation n)) (φ k z) * ‖phaseVelGrad (φ k) z‖ ^ 2 := by
      filter_upwards [(φ_mem k).coeFn_toLp, (hv_mem k).coeFn_toLp] with z hφ_z hv_z
      rw [hφ_z, hv_z, entropyTruncation_second_deriv]
    have hint_1 : Integrable (fun z => entropyTruncation n ((φ_lp k : P → ℝ) z)) μ :=
      integrable_entropyTruncation_Lp n (φ_lp k)
    have hint_2 : Integrable (fun z => lam⁻¹ * (langevinDensityGen U γ (φ k) z *
        deriv (entropyTruncation n) (φ k z))) μ := hgen_int.const_mul lam⁻¹
    have hint_3 : Integrable (fun z => entropyTruncation n (((lam⁻¹ • g_k k : Lp ℝ 2 μ) : P → ℝ) z)) μ :=
      integrable_entropyTruncation_Lp n (lam⁻¹ • g_k k)
    have hint_mono :
        (∫ z, entropyTruncation n ((φ_lp k : P → ℝ) z) ∂μ) -
            ∫ z, lam⁻¹ * (langevinDensityGen U γ (φ k) z * deriv (entropyTruncation n) (φ k z)) ∂μ ≤
          ∫ z, entropyTruncation n (((lam⁻¹ • g_k k : Lp ℝ 2 μ) : P → ℝ) z) ∂μ := by
      rw [← integral_sub hint_1 hint_2]
      exact integral_mono_ae (hint_1.sub hint_2) hint_3 hpt_conv
    rw [integral_const_mul, hgen_eq, ← integral_congr_ae h_ae_curv] at hint_mono
    have halg : -(lam⁻¹ * (-γ * ∫ z, entropyCurvature n ((φ_lp k : P → ℝ) z) *
          ‖(Gφ_lp k : P → V) z‖ ^ 2 ∂μ)) =
        (γ / lam) * ∫ z, entropyCurvature n ((φ_lp k : P → ℝ) z) *
          ‖(Gφ_lp k : P → V) z‖ ^ 2 ∂μ := by
      field_simp [hlam.ne']
    linarith
  have hLHS_tend :
      Tendsto (fun k => (∫ z, entropyTruncation n ((φ_lp k : P → ℝ) z) ∂μ) +
          (γ / lam) * (∫ z, entropyCurvature n ((φ_lp k : P → ℝ) z) * ‖(Gφ_lp k : P → V) z‖ ^ 2 ∂μ))
        atTop
        (𝓝 ((∫ z, entropyTruncation n ((u : P → ℝ) z) ∂μ) +
          (γ / lam) * (∫ z, entropyCurvature n ((u : P → ℝ) z) * ‖(G : P → V) z‖ ^ 2 ∂μ))) := by
    have ht1 := (continuous_integral_entropyTruncation_L2 (μ := μ) n).continuousAt.tendsto.comp hu_tend
    have ht2_lp := tendsto_L2_smul_of_tendsto_L2 hu_tend hG_tend ha_full_cont ha_full_bd
    have ht2 : Tendsto (fun k => ∫ z, entropyCurvature n ((φ_lp k : P → ℝ) z) * ‖(Gφ_lp k : P → V) z‖ ^ 2 ∂μ)
        atTop (𝓝 (∫ z, entropyCurvature n ((u : P → ℝ) z) * ‖(G : P → V) z‖ ^ 2 ∂μ)) := by
      have hsq := ((ht2_lp.norm).pow 2).congr fun k => hcurv_norm_sq (φ_lp k) (Gφ_lp k)
      rwa [hcurv_norm_sq u G] at hsq
    exact ht1.add (tendsto_const_nhds.mul ht2)
  have hRHS_tend :
      Tendsto (fun k => ∫ z, entropyTruncation n (((lam⁻¹ • g_k k : Lp ℝ 2 μ) : P → ℝ) z) ∂μ)
        atTop (𝓝 (∫ z, entropyTruncation n ((f : P → ℝ) z) ∂μ)) :=
    (continuous_integral_entropyTruncation_L2 (μ := μ) n).continuousAt.tendsto.comp hf_k_tend
  exact ⟨hweak_raw, henergy, le_of_tendsto_of_tendsto' hLHS_tend hRHS_tend hk_ineq⟩

private lemma yosidaSemigroup_truncated_entropy_dissipation
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    {γ : ℝ} (hγ : 0 < γ) (m n : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let lam : ℝ := (m : ℝ) + 1
    let g_s : ℝ → Lp ℝ 2 μ := fun s => yosidaSemigroup U hU hZ hK γ hγ.le m s f
    let h_s : ℝ → Lp ℝ 2 μ := fun s =>
      lam • langevinDensityResolvent U hU hZ hK γ hγ.le lam (by positivity) (g_s s)
    ENNReal.ofReal (∫ z, entropyTruncation n ((g_s T : P → ℝ) z) ∂μ) +
        ENNReal.ofReal γ * ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
          (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((h_s t : P → ℝ) z))
          ∂volume.restrict (Ioo 0 T) ≤
      ENNReal.ofReal (∫ z, entropyTruncation n ((f : P → ℝ) z) ∂μ) := by
  intro μ lam g_s h_s
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  let R := langevinDensityResolvent U hU hZ hK γ hγ.le lam hlam
  let GV := langevinDensityResolventVelGrad U hU hZ hK hγ lam hlam
  let G_s : ℝ → Lp V 2 μ := fun s => lam • GV (g_s s)
  let E : ℝ → ℝ := fun s => ∫ z, entropyTruncation n ((g_s s : P → ℝ) z) ∂μ
  let dE : ℝ → ℝ := fun s => ∫ z, deriv (entropyTruncation n) ((g_s s : P → ℝ) z) *
    ((yosidaGen U hU hZ hK γ hγ.le m (g_s s) : Lp ℝ 2 μ) : P → ℝ) z ∂μ
  obtain ⟨C_tay, hC_tay, hTaylor⟩ := entropyTruncation_taylor_bound n
  obtain ⟨C_d, hC_d, hd_bd, _, _⟩ := entropyTruncation_bounded_derivatives_and_growth n
  have hc_dβ : Continuous (deriv (entropyTruncation n)) :=
    continuous_iff_continuousAt.mpr fun r => (entropyTruncation_deriv_hasDerivAt n r).continuousAt
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (dE t) t := by
    intro t
    have hderiv_g : HasDerivAt g_s (yosidaGen U hU hZ hK γ hγ.le m (g_s t)) t := by
      have h0 := hasDerivAt_yosidaSemigroup_apply U hU hZ hK γ hγ.le m f t
      have hcomm := congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => L f)
        (yosidaSemigroup_commute_yosidaGen U hU hZ hK γ hγ.le m m t)
      change HasDerivAt g_s ((yosidaSemigroup U hU hZ hK γ hγ.le m t) (yosidaGen U hU hZ hK γ hγ.le m f)) t at h0
      exact h0.congr_deriv hcomm
    let dβ_g : Lp ℝ 2 μ := ((memLp_const C_d).mono
      (hc_dβ.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (g_s t)))
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg hC_d]
        exact hd_bd ((g_s t : P → ℝ) z))).toLp _
    have hdβ_coe : (dβ_g : P → ℝ) =ᵐ[μ] fun z => deriv (entropyTruncation n) ((g_s t : P → ℝ) z) :=
      MemLp.coeFn_toLp _
    have h_inner_eq : dE t = inner ℝ dβ_g (yosidaGen U hU hZ hK γ hγ.le m (g_s t)) := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hdβ_coe] with z hz
      rw [hz, RCLike.inner_apply, conj_trivial, mul_comm]
    have h_ratio_tend : Tendsto (fun s : ℝ => (s - t)⁻¹ * (E s - E t)) (𝓝[≠] t) (𝓝 (dE t)) := by
      have hcont_g : ContinuousAt g_s t := hderiv_g.continuousAt
      rw [hasDerivAt_iff_tendsto_slope] at hderiv_g
      have hcont_r : Continuous fun x : Lp ℝ 2 μ => inner ℝ dβ_g x :=
        continuous_const.inner continuous_id
      have hlin : Tendsto (fun s : ℝ => inner ℝ dβ_g ((s - t)⁻¹ • (g_s s - g_s t))) (𝓝[≠] t)
          (𝓝 (inner ℝ dβ_g (yosidaGen U hU hZ hK γ hγ.le m (g_s t)))) :=
        ((hcont_r.tendsto (yosidaGen U hU hZ hK γ hγ.le m (g_s t))).comp hderiv_g).congr
          fun s => by simp only [Function.comp_apply, slope_def_module]
      rw [← h_inner_eq] at hlin
      have hdiff_tend : Tendsto (fun s : ℝ =>
          (s - t)⁻¹ * (E s - E t) - inner ℝ dβ_g ((s - t)⁻¹ • (g_s s - g_s t)))
          (𝓝[≠] t) (𝓝 0) := by
        have hnorm_slope : Tendsto (fun s : ℝ => ‖g_s s - g_s t‖ / |s - t|) (𝓝[≠] t)
            (𝓝 ‖yosidaGen U hU hZ hK γ hγ.le m (g_s t)‖) := by
          have h1 := hderiv_g.norm
          refine h1.congr fun s => ?_
          rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv, div_eq_inv_mul]
        have hsq_tend : Tendsto (fun s : ℝ => C_tay * (‖g_s s - g_s t‖ ^ 2 / |s - t|)) (𝓝[≠] t) (𝓝 0) := by
          have hzero : Tendsto (fun s : ℝ => C_tay * ‖g_s s - g_s t‖ * (‖g_s s - g_s t‖ / |s - t|))
              (𝓝[≠] t) (𝓝 (C_tay * 0 * ‖yosidaGen U hU hZ hK γ hγ.le m (g_s t)‖)) := by
            have hsub0 : Tendsto (fun s => ‖g_s s - g_s t‖) (𝓝[≠] t) (𝓝 0) :=
              (tendsto_iff_norm_sub_tendsto_zero.mp hcont_g.tendsto).mono_left nhdsWithin_le_nhds
            exact ((tendsto_const_nhds.mul hsub0).mul hnorm_slope)
          simp only [mul_zero, zero_mul] at hzero
          refine hzero.congr fun s => ?_
          ring
        refine squeeze_zero_norm (fun s => ?_) hsq_tend
        rcases eq_or_ne s t with rfl | hst
        · simp [norm_zero, div_zero]
        · have hsub_st : s - t ≠ 0 := sub_ne_zero.mpr hst
          have heq_inner : inner ℝ dβ_g ((s - t)⁻¹ • (g_s s - g_s t)) =
              (s - t)⁻¹ * ∫ z, deriv (entropyTruncation n) ((g_s t : P → ℝ) z) *
                ((g_s s : P → ℝ) z - (g_s t : P → ℝ) z) ∂μ := by
            rw [inner_smul_right, MeasureTheory.L2.inner_def]
            congr 1
            refine integral_congr_ae ?_
            filter_upwards [hdβ_coe, Lp.coeFn_sub (g_s s) (g_s t)] with z hz1 hz2
            rw [hz1, hz2, Pi.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm]
          have hint_prod : Integrable (fun z => deriv (entropyTruncation n) ((g_s t : P → ℝ) z) *
              ((g_s s : P → ℝ) z - (g_s t : P → ℝ) z)) μ := by
            have hi := ((Lp.memLp (g_s s)).integrable (by norm_num)).sub ((Lp.memLp (g_s t)).integrable (by norm_num))
            refine (hi.norm.const_mul C_d).mono' ?_ ?_
            · exact (hc_dβ.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).mul
                ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))
            · filter_upwards with z
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hd_bd _) (abs_nonneg _)
          have hint_sub : Integrable (fun z => entropyTruncation n ((g_s s : P → ℝ) z) -
              entropyTruncation n ((g_s t : P → ℝ) z)) μ :=
            (integrable_entropyTruncation_Lp n (g_s s)).sub (integrable_entropyTruncation_Lp n (g_s t))
          rw [heq_inner, ← mul_sub, ← integral_sub (integrable_entropyTruncation_Lp n (g_s s))
              (integrable_entropyTruncation_Lp n (g_s t)), ← integral_sub hint_sub hint_prod,
              Real.norm_eq_abs, abs_mul, abs_inv]
          have hint_tay : |∫ z, entropyTruncation n ((g_s s : P → ℝ) z) -
                entropyTruncation n ((g_s t : P → ℝ) z) -
                deriv (entropyTruncation n) ((g_s t : P → ℝ) z) *
                  ((g_s s : P → ℝ) z - (g_s t : P → ℝ) z) ∂μ| ≤
              C_tay * ‖g_s s - g_s t‖ ^ 2 := by
            have hsq_eq : ‖g_s s - g_s t‖ ^ 2 = ∫ z, ((g_s s : P → ℝ) z - (g_s t : P → ℝ) z) ^ 2 ∂μ := by
              rw [← Lp.toLp_coeFn (g_s s - g_s t) (Lp.memLp (g_s s - g_s t)),
                norm_toLp_sq_eq_integral_sq]
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_sub (g_s s) (g_s t)] with z hz
              rw [hz, Pi.sub_apply]
            rw [hsq_eq, ← integral_const_mul]
            refine (norm_integral_le_integral_norm (fun z => entropyTruncation n ((g_s s : P → ℝ) z) -
                entropyTruncation n ((g_s t : P → ℝ) z) -
                deriv (entropyTruncation n) ((g_s t : P → ℝ) z) *
                  ((g_s s : P → ℝ) z - (g_s t : P → ℝ) z))).trans (integral_mono_of_nonneg
              (Eventually.of_forall fun _ => norm_nonneg _) ?_
              (Eventually.of_forall fun z => by
                dsimp only
                rw [Real.norm_eq_abs]
                exact hTaylor _ _))
            have h_int_sq := ((Lp.memLp (g_s s - g_s t)).norm.integrable_sq).const_mul C_tay
            refine h_int_sq.congr ?_
            filter_upwards [Lp.coeFn_sub (g_s s) (g_s t)] with z hz
            rw [hz, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
          calc
            |s - t|⁻¹ * |∫ z, entropyTruncation n ((g_s s : P → ℝ) z) -
                entropyTruncation n ((g_s t : P → ℝ) z) -
                deriv (entropyTruncation n) ((g_s t : P → ℝ) z) *
                  ((g_s s : P → ℝ) z - (g_s t : P → ℝ) z) ∂μ|
              ≤ |s - t|⁻¹ * (C_tay * ‖g_s s - g_s t‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hint_tay (inv_nonneg.mpr (abs_nonneg _))
            _ = C_tay * (‖g_s s - g_s t‖ ^ 2 / |s - t|) := by ring
      simpa only [zero_add] using (hdiff_tend.add hlin).congr fun s => by ring
    rw [hasDerivAt_iff_tendsto_slope]
    refine h_ratio_tend.congr fun s => ?_
    rw [slope_def_module, smul_eq_mul]
  have hdE_cont : Continuous dE := by
    let dβ_map : Lp ℝ 2 μ → Lp ℝ 2 μ := fun u =>
      ((memLp_const C_d).mono
        (hc_dβ.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, Real.norm_of_nonneg hC_d]
          exact hd_bd ((u : P → ℝ) z))).toLp _
    obtain ⟨C_lip, hC_lip, _, hsecond, _⟩ := entropyTruncation_bounded_derivatives_and_growth n
    have hderiv_lip : LipschitzWith ⟨C_lip, hC_lip⟩ (deriv (entropyTruncation n)) := by
      refine lipschitzWith_of_nnNorm_deriv_le
        (fun r => (entropyTruncation_deriv_hasDerivAt n r).differentiableAt) fun r => ?_
      change ‖deriv (deriv (entropyTruncation n)) r‖ ≤ C_lip
      rw [Real.norm_eq_abs]
      exact hsecond r
    have hdβ_cont : Continuous dβ_map := by
      rw [Metric.continuous_iff]
      intro u ε hε
      let L : ℝ := C_lip + 1
      have hL : 0 < L := by positivity
      refine ⟨ε / L, div_pos hε hL, fun {v} huv => ?_⟩
      rw [dist_eq_norm] at huv ⊢
      have hsq : ‖dβ_map v - dβ_map u‖ ^ 2 ≤ (L * ‖v - u‖) ^ 2 := by
        have hm1 : MemLp (fun z => deriv (entropyTruncation n) ((v : P → ℝ) z)) 2 μ :=
          (memLp_const C_d).mono (hc_dβ.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v))
            (Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs, Real.norm_of_nonneg hC_d]; exact hd_bd ((v : P → ℝ) z))
        have hm2 : MemLp (fun z => deriv (entropyTruncation n) ((u : P → ℝ) z)) 2 μ :=
          (memLp_const C_d).mono (hc_dβ.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
            (Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs, Real.norm_of_nonneg hC_d]; exact hd_bd ((u : P → ℝ) z))
        change ‖hm1.toLp _ - hm2.toLp _‖ ^ 2 ≤ _
        rw [← MemLp.toLp_sub hm1 hm2, norm_toLp_sq_eq_integral_norm_sq, mul_pow]
        conv_rhs => rw [← Lp.toLp_coeFn (v - u) (Lp.memLp (v - u)), norm_toLp_sq_eq_integral_norm_sq]
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          ((Lp.memLp (v - u)).norm.integrable_sq.const_mul _) ?_
        filter_upwards [Lp.coeFn_sub v u] with z hz
        dsimp only [Pi.sub_apply]
        rw [hz, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
        have hlip : |deriv (entropyTruncation n) ((v : P → ℝ) z) -
            deriv (entropyTruncation n) ((u : P → ℝ) z)| ≤
            L * |(v : P → ℝ) z - (u : P → ℝ) z| := by
          have h0 := hderiv_lip.dist_le_mul ((v : P → ℝ) z) ((u : P → ℝ) z)
          rw [Real.dist_eq, Real.dist_eq] at h0
          exact h0.trans (mul_le_mul_of_nonneg_right
            (show (C_lip : ℝ) ≤ L from by dsimp only [L]; linarith) (abs_nonneg _))
        rw [← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
      have hle : ‖dβ_map v - dβ_map u‖ ≤ L * ‖v - u‖ :=
        le_of_sq_le_sq hsq (mul_nonneg hL.le (norm_nonneg _))
      calc
        ‖dβ_map v - dβ_map u‖ ≤ L * ‖v - u‖ := hle
        _ < L * (ε / L) := mul_lt_mul_of_pos_left huv hL
        _ = ε := mul_div_cancel₀ _ hL.ne'
    have hg_cont : Continuous g_s :=
      continuous_iff_continuousAt.mpr fun s =>
        (hasDerivAt_yosidaSemigroup_apply U hU hZ hK γ hγ.le m f s).continuousAt
    have hcont_inner : Continuous fun s => inner ℝ (dβ_map (g_s s)) (yosidaGen U hU hZ hK γ hγ.le m (g_s s)) :=
      continuous_inner.comp ((hdβ_cont.comp hg_cont).prodMk
        ((yosidaGen U hU hZ hK γ hγ.le m).continuous.comp hg_cont))
    refine hcont_inner.congr fun s => ?_
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(MemLp.coeFn_toLp _ : (dβ_map (g_s s) : P → ℝ) =ᵐ[μ] _)] with z hz
    rw [hz, RCLike.inner_apply, conj_trivial, mul_comm]
  have hdE_le (s : ℝ) :
      dE s + γ * ∫ z, entropyCurvature n ((h_s s : P → ℝ) z) * ‖(G_s s : P → V) z‖ ^ 2 ∂μ ≤ 0 := by
    have hdis := resolvent_entropy_dissipation_and_weakGrad U hU hZ hK hγ hlam n (g_s s)
    have hyos_eq : yosidaGen U hU hZ hK γ hγ.le m (g_s s) = lam • (h_s s - g_s s) :=
      yosidaGen_apply U hU hZ hK γ hγ.le m (g_s s)
    have hdE_eq : dE s = lam * ∫ z, deriv (entropyTruncation n) ((g_s s : P → ℝ) z) *
        ((h_s s : P → ℝ) z - (g_s s : P → ℝ) z) ∂μ := by
      dsimp only [dE]
      rw [hyos_eq, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul lam (h_s s - g_s s), Lp.coeFn_sub (h_s s) (g_s s)] with z h0 h1
      rw [h0, Pi.smul_apply, smul_eq_mul, h1, Pi.sub_apply]
      ring
    have hint_diff : Integrable (fun z => deriv (entropyTruncation n) ((g_s s : P → ℝ) z) *
        ((h_s s : P → ℝ) z - (g_s s : P → ℝ) z)) μ := by
      have hi := ((Lp.memLp (h_s s)).integrable (by norm_num)).sub
        ((Lp.memLp (g_s s)).integrable (by norm_num))
      refine (hi.norm.const_mul C_d).mono' ?_ ?_
      · exact (hc_dβ.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).mul
          ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))
      · filter_upwards with z
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hd_bd _) (abs_nonneg _)
    have hconv_int : ∫ z, deriv (entropyTruncation n) ((g_s s : P → ℝ) z) *
          ((h_s s : P → ℝ) z - (g_s s : P → ℝ) z) ∂μ ≤
        (∫ z, entropyTruncation n ((h_s s : P → ℝ) z) ∂μ) -
          ∫ z, entropyTruncation n ((g_s s : P → ℝ) z) ∂μ := by
      rw [← integral_sub (integrable_entropyTruncation_Lp n (h_s s))
        (integrable_entropyTruncation_Lp n (g_s s))]
      refine integral_mono hint_diff
        ((integrable_entropyTruncation_Lp n (h_s s)).sub (integrable_entropyTruncation_Lp n (g_s s)))
        fun z => entropyTruncation_convex_ineq n ((g_s s : P → ℝ) z) ((h_s s : P → ℝ) z)
    have hmul_conv := mul_le_mul_of_nonneg_left hconv_int hlam.le
    have hmul_dis := mul_le_mul_of_nonneg_left hdis.2.2 hlam.le
    have hl : lam * (γ / lam * ∫ z, entropyCurvature n ((h_s s : P → ℝ) z) *
        ‖(G_s s : P → V) z‖ ^ 2 ∂μ) =
        γ * ∫ z, entropyCurvature n ((h_s s : P → ℝ) z) * ‖(G_s s : P → V) z‖ ^ 2 ∂μ := by
      field_simp [hlam.ne']
    linarith
  have hcurv_cont : Continuous fun s : ℝ =>
      ∫ z, entropyCurvature n ((h_s s : P → ℝ) z) * ‖(G_s s : P → V) z‖ ^ 2 ∂μ := by
    let a_full : ℝ → ℝ := sqrtEntropyCurvature n
    have ha_full_cont : Continuous a_full := sqrtEntropyCurvature_continuous n
    let C_full : ℝ := Real.sqrt ((n : ℝ) + 2)
    have ha_full_bd : ∀ r, |a_full r| ≤ C_full := fun r => by
      rw [abs_of_nonneg (sqrtEntropyCurvature_nonneg n r)]
      exact sqrtEntropyCurvature_le n r
    have hg_cont : Continuous g_s :=
      continuous_iff_continuousAt.mpr fun s =>
        (hasDerivAt_yosidaSemigroup_apply U hU hZ hK γ hγ.le m f s).continuousAt
    have hh_cont : Continuous h_s := (lam • R).continuous.comp hg_cont
    have hG_cont : Continuous G_s := (lam • GV).continuous.comp hg_cont
    have hl_cont : Continuous fun s =>
        ‖(memLp_smul_bounded_of_memLp ha_full_cont ha_full_bd (h_s s) (G_s s)).toLp
          (fun z => a_full ((h_s s : P → ℝ) z) • (G_s s : P → V) z)‖ ^ 2 := by
      rw [continuous_iff_continuousAt]
      intro s₀
      have ht := tendsto_L2_smul_of_tendsto_L2 (hh_cont.continuousAt (x := s₀))
        (hG_cont.continuousAt (x := s₀)) ha_full_cont ha_full_bd
      exact (ht.norm).pow 2
    refine hl_cont.congr fun s => ?_
    rw [norm_toLp_V_sq_eq_integral_sq]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [a_full, sqrtEntropyCurvature]
    rw [Real.sq_sqrt (entropyCurvature_nonneg n _)]
  have hint_ftc : E T - E 0 = ∫ s in (0 : ℝ)..T, dE s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hE_deriv s)
      (hdE_cont.intervalIntegrable (μ := volume) 0 T)).symm
  have hint_curv_le : E T + γ * ∫ s in (0 : ℝ)..T,
        (∫ z, entropyCurvature n ((h_s s : P → ℝ) z) * ‖(G_s s : P → V) z‖ ^ 2 ∂μ) ≤ E 0 := by
    have hle0 : ∫ s in (0 : ℝ)..T, (dE s + γ * ∫ z, entropyCurvature n ((h_s s : P → ℝ) z) *
        ‖(G_s s : P → V) z‖ ^ 2 ∂μ) ≤ 0 := by
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hT
        ((hdE_cont.add (continuous_const.mul hcurv_cont)).intervalIntegrable (μ := volume) 0 T)
        (intervalIntegrable_const (μ := volume) (c := (0 : ℝ))) fun s _ => hdE_le s
      simpa only [intervalIntegral.integral_zero, Pi.add_apply, Pi.mul_apply] using hmono
    have heq_add : (∫ s in (0 : ℝ)..T, (dE s + γ * ∫ z, entropyCurvature n ((h_s s : P → ℝ) z) *
          ‖(G_s s : P → V) z‖ ^ 2 ∂μ)) =
        (∫ s in (0 : ℝ)..T, dE s) + γ * ∫ s in (0 : ℝ)..T,
          (∫ z, entropyCurvature n ((h_s s : P → ℝ) z) * ‖(G_s s : P → V) z‖ ^ 2 ∂μ) := by
      have h_int2 : IntervalIntegrable (fun s => γ * ∫ z, entropyCurvature n ((h_s s : P → ℝ) z) *
          ‖(G_s s : P → V) z‖ ^ 2 ∂μ) volume 0 T :=
        (continuous_const.mul hcurv_cont).intervalIntegrable 0 T
      rw [intervalIntegral.integral_add (hdE_cont.intervalIntegrable 0 T) h_int2,
        intervalIntegral.integral_const_mul]
    linarith
  have hE0_eq : E 0 = ∫ z, entropyTruncation n ((f : P → ℝ) z) ∂μ := by
    dsimp only [E, g_s]
    rw [yosidaSemigroup_zero, one_apply_eq_self]
  have hcurv_nn (s : ℝ) : 0 ≤ ∫ z, entropyCurvature n ((h_s s : P → ℝ) z) * ‖(G_s s : P → V) z‖ ^ 2 ∂μ :=
    integral_nonneg fun z => mul_nonneg (entropyCurvature_nonneg n _) (sq_nonneg _)
  have hlhs_lin : ENNReal.ofReal (E T) + ENNReal.ofReal γ * ENNReal.ofReal (∫ s in (0 : ℝ)..T,
      ∫ z, entropyCurvature n ((h_s s : P → ℝ) z) * ‖(G_s s : P → V) z‖ ^ 2 ∂μ) ≤
      ENNReal.ofReal (E 0) := by
    rw [← ENNReal.ofReal_mul hγ.le,
      ← ENNReal.ofReal_add (integral_nonneg fun _ => entropyTruncation_nonneg n _)
        (mul_nonneg hγ.le (intervalIntegral.integral_nonneg hT fun s _ => hcurv_nn s))]
    exact ENNReal.ofReal_le_ofReal hint_curv_le
  have hl_eq : ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
        (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((h_s t : P → ℝ) z))
        ∂volume.restrict (Ioo 0 T) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..T,
        ∫ z, entropyCurvature n ((h_s s : P → ℝ) z) * ‖(G_s s : P → V) z‖ ^ 2 ∂μ) := by
    have hpt (s : ℝ) :
        (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
          (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((h_s s : P → ℝ) z)) =
        ENNReal.ofReal (∫ z, entropyCurvature n ((h_s s : P → ℝ) z) * ‖(G_s s : P → V) z‖ ^ 2 ∂μ) :=
      (resolvent_entropy_dissipation_and_weakGrad U hU hZ hK hγ hlam n (g_s s)).2.1
    simp_rw [hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hcurv_cont.intervalIntegrable 0 T |> (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp)
      (Eventually.of_forall hcurv_nn),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT]
  rw [hl_eq, ← hE0_eq]
  exact hlhs_lin

private lemma langevinDensitySemigroupL2_truncated_entropy_dissipation
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    {γ : ℝ} (hγ : 0 < γ) (n : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (f : Lp ℝ 2 ((gibbsMeasure volume U hZ).prod (stdGaussian V))) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let g_t : ℝ → Lp ℝ 2 μ := fun t => langevinDensitySemigroupL2 U hU hZ hK γ hγ.le t f
    ENNReal.ofReal (∫ z, entropyTruncation n ((g_t T : P → ℝ) z) ∂μ) +
        ENNReal.ofReal γ * ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
          (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z))
          ∂volume.restrict (Ioo 0 T) ≤
      ENNReal.ofReal (∫ z, entropyTruncation n ((f : P → ℝ) z) ∂μ) := by
  intro μ g_t
  have hback : volume ≪ μ := volume_ac_gibbs_prod U hU hZ
  let h_m : ℕ → ℝ → Lp ℝ 2 μ := fun m s =>
    ((m : ℝ) + 1) • langevinDensityResolvent U hU hZ hK γ hγ.le ((m : ℝ) + 1) (by positivity)
      (yosidaSemigroup U hU hZ hK γ hγ.le m s f)
  have hm_tend (s : ℝ) (hs : 0 ≤ s) : Tendsto (fun m => h_m m s) atTop (𝓝 (g_t s)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let R : ℕ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := fun m => ((m : ℝ) + 1) •
      langevinDensityResolvent U hU hZ hK γ hγ.le ((m : ℝ) + 1) (by positivity)
    have hR_norm (m : ℕ) : ‖R m‖ ≤ 1 := by
      dsimp only [R]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc ((m : ℝ) + 1) * ‖langevinDensityResolvent U hU hZ hK γ hγ.le ((m : ℝ) + 1) (by positivity)‖
        ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (opNorm_langevinDensityResolvent_le U hU hZ hK γ hγ.le _ (by positivity))
              (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have h1 : Tendsto (fun m : ℕ => ‖R m (g_t s) - g_t s‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp
        (tendsto_smul_langevinDensityResolvent U hU hZ hK γ hγ.le (g_t s))
    have h2 : Tendsto (fun m : ℕ => ‖yosidaSemigroup U hU hZ hK γ hγ.le m s f - g_t s‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp
        (tendsto_yosidaSemigroup_apply U hU hZ hK γ hγ.le hs f)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
      (by simpa only [add_zero] using h2.add h1)
    have hsplit : h_m m s - g_t s =
        R m (yosidaSemigroup U hU hZ hK γ hγ.le m s f - g_t s) + (R m (g_t s) - g_t s) := by
      dsimp only [h_m, R]
      simp only [smul_apply, map_sub]
      abel
    rw [hsplit]
    have hle1 : ‖R m (yosidaSemigroup U hU hZ hK γ hγ.le m s f - g_t s)‖ ≤
        ‖yosidaSemigroup U hU hZ hK γ hγ.le m s f - g_t s‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_right (hR_norm m) (norm_nonneg _)).trans_eq (one_mul _))
    exact (norm_add_le _ _).trans (add_le_add hle1 le_rfl)
  have hT_tend : Tendsto (fun m => ENNReal.ofReal (∫ z, entropyTruncation n ((h_m m T : P → ℝ) z) ∂μ))
      atTop (𝓝 (ENNReal.ofReal (∫ z, entropyTruncation n ((g_t T : P → ℝ) z) ∂μ))) := by
    have ht := (continuous_integral_entropyTruncation_L2 (μ := μ) n).continuousAt.tendsto.comp
      (hm_tend T hT)
    exact (ENNReal.continuous_ofReal.tendsto _).comp ht
  have hlsc_int (s : ℝ) (hs : 0 ≤ s) :
      (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
          (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((g_t s : P → ℝ) z)) ≤
        liminf (fun m => (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
          (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((h_m m s : P → ℝ) z)))
          atTop := by
    have hlim_lp : Tendsto (fun m => halfSqrtLp_L2 (μ := μ) n (h_m m s)) atTop
        (𝓝 (halfSqrtLp_L2 (μ := μ) n (g_t s))) :=
      (continuous_halfSqrtLp_L2 (μ := μ) n).continuousAt.tendsto.comp (hm_tend s hs)
    have hbase := weakGradientEnergy_gibbs_le_liminf U hU hZ hlim_lp
    have heq_m (m : ℕ) :
        weakGradientEnergy μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
          (halfSqrtLp_L2 (μ := μ) n (h_m m s) : P → ℝ) =
        weakGradientEnergy μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
          (fun z => halfSqrtEntropyPrimitive n ((h_m m s : P → ℝ) z)) :=
      weakGradientEnergy_congr_ae μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
        (hback.ae_le (memLp_halfSqrtEntropyPrimitive n (h_m m s)).coeFn_toLp)
    have heq_0 :
        weakGradientEnergy μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
          (halfSqrtLp_L2 (μ := μ) n (g_t s) : P → ℝ) =
        weakGradientEnergy μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
          (fun z => halfSqrtEntropyPrimitive n ((g_t s : P → ℝ) z)) :=
      weakGradientEnergy_congr_ae μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
        (hback.ae_le (memLp_halfSqrtEntropyPrimitive n (g_t s)).coeFn_toLp)
    dsimp only [μ, h_m, g_t] at heq_m heq_0 hbase ⊢
    simp_rw [heq_m, heq_0] at hbase
    refine (mul_le_mul_of_nonneg_left hbase (by positivity)).trans ?_
    exact ennreal_mul_liminf_le (by simp) _
  have hmeas_m (m : ℕ) : Measurable (fun s =>
      (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
        (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((h_m m s : P → ℝ) z))) := by
    have hcont_y : Continuous fun s => yosidaSemigroup U hU hZ hK γ hγ.le m s f :=
      continuous_iff_continuousAt.mpr fun s =>
        (hasDerivAt_yosidaSemigroup_apply U hU hZ hK γ hγ.le m f s).continuousAt
    have hcont_hm : Continuous fun s => halfSqrtLp_L2 (μ := μ) n (h_m m s) :=
      (continuous_halfSqrtLp_L2 (μ := μ) n).comp
        ((((m : ℝ) + 1) • langevinDensityResolvent U hU hZ hK γ hγ.le ((m : ℝ) + 1)
          (by positivity)).continuous.comp hcont_y)
    have hmg := (measurable_weakGradientEnergy_gibbs U hU hZ _ hcont_hm).const_mul (4 : ℝ≥0∞)
    have heq_fn : (fun s => (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
          (ContinuousLinearMap.inr ℝ V V) (halfSqrtLp_L2 (μ := μ) n (h_m m s) : P → ℝ)) =
        fun s => (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
          (ContinuousLinearMap.inr ℝ V V)
          (fun z => halfSqrtEntropyPrimitive n ((h_m m s : P → ℝ) z)) := by
      funext s
      congr 1
      exact weakGradientEnergy_congr_ae μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
        (hback.ae_le (memLp_halfSqrtEntropyPrimitive n (h_m m s)).coeFn_toLp)
    rwa [← heq_fn]
  have hfatou : ∫⁻ s, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
        (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((g_t s : P → ℝ) z))
        ∂volume.restrict (Ioo 0 T) ≤
      liminf (fun m => ∫⁻ s, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
        (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((h_m m s : P → ℝ) z))
        ∂volume.restrict (Ioo 0 T)) atTop := by
    calc
      ∫⁻ s, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
            (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((g_t s : P → ℝ) z))
            ∂volume.restrict (Ioo 0 T)
        ≤ ∫⁻ s, liminf (fun m => (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
            (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((h_m m s : P → ℝ) z)))
            atTop ∂volume.restrict (Ioo 0 T) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            exact hlsc_int s hs.1.le
      _ ≤ liminf (fun m => ∫⁻ s, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
            (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((h_m m s : P → ℝ) z))
            ∂volume.restrict (Ioo 0 T)) atTop :=
            lintegral_liminf_le hmeas_m
  have hm_bd (m : ℕ) :
      ENNReal.ofReal (∫ z, entropyTruncation n ((yosidaSemigroup U hU hZ hK γ hγ.le m T f : P → ℝ) z) ∂μ) +
          ENNReal.ofReal γ * ∫⁻ s, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
            (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((h_m m s : P → ℝ) z))
            ∂volume.restrict (Ioo 0 T) ≤
        ENNReal.ofReal (∫ z, entropyTruncation n ((f : P → ℝ) z) ∂μ) :=
    yosidaSemigroup_truncated_entropy_dissipation U hU hZ hK hγ m n hT f
  have hg_T_tend : Tendsto (fun m => ENNReal.ofReal
      (∫ z, entropyTruncation n ((yosidaSemigroup U hU hZ hK γ hγ.le m T f : P → ℝ) z) ∂μ))
      atTop (𝓝 (ENNReal.ofReal (∫ z, entropyTruncation n ((g_t T : P → ℝ) z) ∂μ))) := by
    have ht := (continuous_integral_entropyTruncation_L2 (μ := μ) n).continuousAt.tendsto.comp
      (tendsto_yosidaSemigroup_apply U hU hZ hK γ hγ.le hT f)
    exact (ENNReal.continuous_ofReal.tendsto _).comp ht
  have hsum_le : ENNReal.ofReal (∫ z, entropyTruncation n ((g_t T : P → ℝ) z) ∂μ) +
      ENNReal.ofReal γ * ∫⁻ s, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
        (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((g_t s : P → ℝ) z))
        ∂volume.restrict (Ioo 0 T) ≤
      liminf (fun m => ENNReal.ofReal (∫ z, entropyTruncation n
          ((yosidaSemigroup U hU hZ hK γ hγ.le m T f : P → ℝ) z) ∂μ) +
        ENNReal.ofReal γ * ∫⁻ s, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
          (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((h_m m s : P → ℝ) z))
          ∂volume.restrict (Ioo 0 T)) atTop := by
    have hmul_fatou : ENNReal.ofReal γ * ∫⁻ s, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
          (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((g_t s : P → ℝ) z))
          ∂volume.restrict (Ioo 0 T) ≤
        liminf (fun m => ENNReal.ofReal γ * ∫⁻ s, (4 : ℝ≥0∞) * weakGradientEnergy μ
          (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
          (fun z => halfSqrtEntropyPrimitive n ((h_m m s : P → ℝ) z)) ∂volume.restrict (Ioo 0 T))
          atTop :=
      (mul_le_mul_of_nonneg_left hfatou (by positivity)).trans
        (ennreal_mul_liminf_le (by simp) _)
    have hadd_le := add_le_add
      (le_refl (ENNReal.ofReal (∫ z, entropyTruncation n ((g_t T : P → ℝ) z) ∂μ))) hmul_fatou
    exact hadd_le.trans (ennreal_tendsto_add_liminf_le hg_T_tend)
  exact hsum_le.trans (liminf_le_of_frequently_le' (Eventually.of_forall hm_bd).frequently)

theorem langevinDensitySemigroupL1_fisher_le_klDiv
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    {γ : ℝ} (hγ : 0 < γ) {T : ℝ} (hT : 0 ≤ T)
    (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hf0 : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)] (f : P → ℝ))
    (hf1 : (∫ z, (f : P → ℝ) z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let g_t : ℝ → Lp ℝ 1 μ := fun t => langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f
    klDiv (μ.withDensity (fun z => ENNReal.ofReal ((g_t T : P → ℝ) z))) μ +
        ENNReal.ofReal γ * ∫⁻ t, velocityFisherInformation U hZ (g_t t : P → ℝ)
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le t hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f).trans hf1)
          ∂volume.restrict (Ioo 0 T) ≤
      klDiv (μ.withDensity (fun z => ENNReal.ofReal ((f : P → ℝ) z))) μ := by
  intro μ g_t
  have hback : volume ≪ μ := volume_ac_gibbs_prod U hU hZ
  have hstep_n (n : ℕ) :
      ENNReal.ofReal (∫ z, entropyTruncation n ((g_t T : P → ℝ) z) ∂μ) +
          ENNReal.ofReal γ * ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
            (ContinuousLinearMap.inr ℝ V V)
            (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z))
            ∂volume.restrict (Ioo 0 T) ≤
        ENNReal.ofReal (∫ z, entropyTruncation n ((f : P → ℝ) z) ∂μ) := by
    let f_k_fun (k : ℕ) (z : P) : ℝ := max 0 (min ((f : P → ℝ) z) (k : ℝ))
    have hf_k_meas (k : ℕ) : AEStronglyMeasurable (f_k_fun k) μ :=
      (continuous_const.max (continuous_id.min continuous_const)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable f)
    have hf_k_mem2 (k : ℕ) : MemLp (f_k_fun k) 2 μ := by
      refine (memLp_const (k : ℝ)).mono (hf_k_meas k) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg k)]
      exact abs_le.mpr ⟨by linarith [le_max_left (0 : ℝ) (min ((f : P → ℝ) z) (k : ℝ))],
        max_le (Nat.cast_nonneg k) (min_le_right _ _)⟩
    have hf_k_mem1 (k : ℕ) : MemLp (f_k_fun k) 1 μ := (hf_k_mem2 k).mono_exponent one_le_two
    let f_k1 (k : ℕ) : Lp ℝ 1 μ := (hf_k_mem1 k).toLp (f_k_fun k)
    let f_k2 (k : ℕ) : Lp ℝ 2 μ := (hf_k_mem2 k).toLp (f_k_fun k)
    have hf_k1_tend : Tendsto f_k1 atTop (𝓝 f) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h_int_tend : Tendsto (fun k : ℕ => ∫ z, |f_k_fun k z - (f : P → ℝ) z| ∂μ) atTop (𝓝 0) := by
        have hm (k : ℕ) : AEStronglyMeasurable (fun z => |f_k_fun k z - (f : P → ℝ) z|) μ :=
          ((hf_k_meas k).sub (Lp.aestronglyMeasurable f)).norm
        have hbd (k : ℕ) : ∀ᵐ z ∂μ, ‖|f_k_fun k z - (f : P → ℝ) z|‖ ≤ |(f : P → ℝ) z| := by
          filter_upwards [hf0] with z hz
          dsimp only [Pi.zero_apply] at hz
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_of_nonneg hz]
          have h0 : 0 ≤ f_k_fun k z := le_max_left _ _
          have hle : f_k_fun k z ≤ (f : P → ℝ) z := max_le hz (min_le_left _ _)
          rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          linarith
        have hpt : ∀ᵐ z ∂μ, Tendsto (fun k : ℕ => |f_k_fun k z - (f : P → ℝ) z|) atTop (𝓝 0) := by
          filter_upwards [hf0] with z hz
          dsimp only [Pi.zero_apply] at hz
          obtain ⟨N, hN⟩ := exists_nat_ge ((f : P → ℝ) z)
          refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun k hk => ?_)
          have hfk : (f : P → ℝ) z ≤ (k : ℝ) := hN.trans (by exact_mod_cast hk)
          dsimp only [f_k_fun]
          rw [min_eq_left hfk, max_eq_right hz, sub_self, abs_zero]
        simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
          (fun z => |(f : P → ℝ) z|) hm ((Lp.memLp f).integrable le_rfl).abs hbd hpt
      refine h_int_tend.congr fun k => ?_
      rw [norm_L1_eq_integral_abs_prob (f_k1 k - f)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (f_k1 k) f, (hf_k_mem1 k).coeFn_toLp] with z h0 h1
      rw [h0, Pi.sub_apply, h1]
    let g_k1 (k : ℕ) (t : ℝ) : Lp ℝ 1 μ := langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t (f_k1 k)
    let g_k2 (k : ℕ) (t : ℝ) : Lp ℝ 2 μ := langevinDensitySemigroupL2 U hU hZ hK γ hγ.le t (f_k2 k)
    have hg_k_mem2 (k : ℕ) (t : ℝ) : MemLp (g_k1 k t : P → ℝ) 2 μ := by
      have hfk_mem2 : MemLp (f_k1 k : P → ℝ) 2 μ := (hf_k_mem2 k).ae_eq (hf_k_mem1 k).coeFn_toLp.symm
      exact (Lp.memLp (langevinDensitySemigroupL2 U hU hZ hK γ hγ.le t (hfk_mem2.toLp _))).ae_eq
        (langevinDensitySemigroupL1_apply_L2 U hU hZ hK γ hγ.le t (f_k1 k) hfk_mem2).symm
    have hg_k_ae_eq (k : ℕ) (t : ℝ) : (g_k1 k t : P → ℝ) =ᵐ[μ] (g_k2 k t : P → ℝ) := by
      have hfk_mem2 : MemLp (f_k1 k : P → ℝ) 2 μ := (hf_k_mem2 k).ae_eq (hf_k_mem1 k).coeFn_toLp.symm
      have htoLp : hfk_mem2.toLp _ = f_k2 k :=
        Lp.ext ((hfk_mem2.coeFn_toLp).trans ((hf_k_mem1 k).coeFn_toLp.trans (hf_k_mem2 k).coeFn_toLp.symm))
      exact (langevinDensitySemigroupL1_apply_L2 U hU hZ hK γ hγ.le t (f_k1 k) hfk_mem2).trans
        (by rw [htoLp])
    have hg_k1_tend (t : ℝ) : Tendsto (fun k => g_k1 k t) atTop (𝓝 (g_t t)) :=
      (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t).continuous.tendsto f |>.comp hf_k1_tend
    have hk_bd (k : ℕ) :
        ENNReal.ofReal (∫ z, entropyTruncation n ((g_k1 k T : P → ℝ) z) ∂μ) +
            ENNReal.ofReal γ * ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
              (ContinuousLinearMap.inr ℝ V V)
              (fun z => halfSqrtEntropyPrimitive n ((g_k1 k t : P → ℝ) z))
              ∂volume.restrict (Ioo 0 T) ≤
          ENNReal.ofReal (∫ z, entropyTruncation n ((f_k1 k : P → ℝ) z) ∂μ) := by
      have h2 := langevinDensitySemigroupL2_truncated_entropy_dissipation U hU hZ hK hγ n hT (f_k2 k)
      have heq_f : ∫ z, entropyTruncation n ((f_k1 k : P → ℝ) z) ∂μ =
          ∫ z, entropyTruncation n ((f_k2 k : P → ℝ) z) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(hf_k_mem1 k).coeFn_toLp, (hf_k_mem2 k).coeFn_toLp] with z h1 h2z
        rw [h1, h2z]
      have heq_T : ∫ z, entropyTruncation n ((g_k1 k T : P → ℝ) z) ∂μ =
          ∫ z, entropyTruncation n ((g_k2 k T : P → ℝ) z) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hg_k_ae_eq k T] with z hz
        rw [hz]
      have heq_t (t : ℝ) :
          weakGradientEnergy μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
            (fun z => halfSqrtEntropyPrimitive n ((g_k1 k t : P → ℝ) z)) =
          weakGradientEnergy μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
            (fun z => halfSqrtEntropyPrimitive n ((g_k2 k t : P → ℝ) z)) :=
        weakGradientEnergy_congr_ae μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
          (Filter.Eventually.mono (hback.ae_le (hg_k_ae_eq k t)) fun z hz => congrArg (halfSqrtEntropyPrimitive n) hz)
      change (ENNReal.ofReal (∫ z, entropyTruncation n ((g_k2 k T : P → ℝ) z) ∂μ) +
            ENNReal.ofReal γ * ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
              (ContinuousLinearMap.inr ℝ V V)
              (fun z => halfSqrtEntropyPrimitive n ((g_k2 k t : P → ℝ) z))
              ∂volume.restrict (Ioo 0 T)) ≤
          ENNReal.ofReal (∫ z, entropyTruncation n ((f_k2 k : P → ℝ) z) ∂μ) at h2
      simpa only [← heq_f, ← heq_T, ← heq_t] using h2
    have hmeas_k (k : ℕ) : Measurable (fun t =>
        (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
          (ContinuousLinearMap.inr ℝ V V)
          (fun z => halfSqrtEntropyPrimitive n ((g_k1 k t : P → ℝ) z))) := by
      have hcont_gk2 : Continuous fun t =>
          halfSqrtLp_L2 (μ := μ) n (g_k2 k t) :=
        (continuous_halfSqrtLp_L2 (μ := μ) n).comp
          (continuous_langevinDensitySemigroupL2_apply U hU hZ hK γ hγ.le (f_k2 k))
      have hmg := (measurable_weakGradientEnergy_gibbs U hU hZ _ hcont_gk2).const_mul (4 : ℝ≥0∞)
      have heq_fn : (fun t => (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
            (ContinuousLinearMap.inr ℝ V V) (halfSqrtLp_L2 (μ := μ) n (g_k2 k t) : P → ℝ)) =
          fun t => (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
            (ContinuousLinearMap.inr ℝ V V)
            (fun z => halfSqrtEntropyPrimitive n ((g_k1 k t : P → ℝ) z)) := by
        funext t
        congr 1
        refine weakGradientEnergy_congr_ae μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V) ?_
        filter_upwards [hback.ae_le (memLp_halfSqrtEntropyPrimitive n (g_k2 k t)).coeFn_toLp,
          hback.ae_le (hg_k_ae_eq k t)] with z h0 h1
        change (halfSqrtLp_L2 (μ := μ) n (g_k2 k t) : P → ℝ) z =
          halfSqrtEntropyPrimitive n ((g_k2 k t : P → ℝ) z) at h0
        rw [h0, h1]
      rwa [← heq_fn]
    have hlsc_k (t : ℝ) :
        (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
            (ContinuousLinearMap.inr ℝ V V)
            (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z)) ≤
          liminf (fun k => (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
            (ContinuousLinearMap.inr ℝ V V)
            (fun z => halfSqrtEntropyPrimitive n ((g_k1 k t : P → ℝ) z))) atTop := by
      have hlim_lp : Tendsto (fun k => halfSqrtLp_L1 (μ := μ) n (g_k1 k t)) atTop
          (𝓝 (halfSqrtLp_L1 (μ := μ) n (g_t t))) :=
        (continuous_halfSqrtLp_L1 (μ := μ) n).continuousAt.tendsto.comp (hg_k1_tend t)
      have hbase := weakGradientEnergy_gibbs_le_liminf U hU hZ hlim_lp
      have heq_k (k : ℕ) :
          weakGradientEnergy μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
            (halfSqrtLp_L1 (μ := μ) n (g_k1 k t) : P → ℝ) =
          weakGradientEnergy μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
            (fun z => halfSqrtEntropyPrimitive n ((g_k1 k t : P → ℝ) z)) :=
        weakGradientEnergy_congr_ae μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
          (hback.ae_le (memLp_halfSqrtEntropyPrimitive n (g_k1 k t)).coeFn_toLp)
      have heq_0 :
          weakGradientEnergy μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
            (halfSqrtLp_L1 (μ := μ) n (g_t t) : P → ℝ) =
          weakGradientEnergy μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
            (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z)) :=
        weakGradientEnergy_congr_ae μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
          (hback.ae_le (memLp_halfSqrtEntropyPrimitive n (g_t t)).coeFn_toLp)
      dsimp only [μ, g_k1, g_t] at heq_k heq_0 hbase ⊢
      simp_rw [heq_k, heq_0] at hbase
      exact (mul_le_mul_of_nonneg_left hbase (by positivity)).trans
        (ennreal_mul_liminf_le (by simp) _)
    have hfatou_k :
        ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
            (ContinuousLinearMap.inr ℝ V V)
            (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z))
            ∂volume.restrict (Ioo 0 T) ≤
          liminf (fun k => ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
            (ContinuousLinearMap.inr ℝ V V)
            (fun z => halfSqrtEntropyPrimitive n ((g_k1 k t : P → ℝ) z))
            ∂volume.restrict (Ioo 0 T)) atTop := by
      calc
        ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
              (ContinuousLinearMap.inr ℝ V V)
              (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z))
              ∂volume.restrict (Ioo 0 T)
          ≤ ∫⁻ t, liminf (fun k => (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
              (ContinuousLinearMap.inr ℝ V V)
              (fun z => halfSqrtEntropyPrimitive n ((g_k1 k t : P → ℝ) z)))
              atTop ∂volume.restrict (Ioo 0 T) :=
              lintegral_mono fun t => hlsc_k t
        _ ≤ liminf (fun k => ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
              (ContinuousLinearMap.inr ℝ V V)
              (fun z => halfSqrtEntropyPrimitive n ((g_k1 k t : P → ℝ) z))
              ∂volume.restrict (Ioo 0 T)) atTop :=
              lintegral_liminf_le hmeas_k
    have hT_k_tend :
        Tendsto (fun k => ENNReal.ofReal (∫ z, entropyTruncation n ((g_k1 k T : P → ℝ) z) ∂μ))
          atTop (𝓝 (ENNReal.ofReal (∫ z, entropyTruncation n ((g_t T : P → ℝ) z) ∂μ))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((continuous_integral_entropyTruncation_L1 (μ := μ) n).continuousAt.tendsto.comp (hg_k1_tend T))
    have hf_k_tend_ent :
        Tendsto (fun k => ENNReal.ofReal (∫ z, entropyTruncation n ((f_k1 k : P → ℝ) z) ∂μ))
          atTop (𝓝 (ENNReal.ofReal (∫ z, entropyTruncation n ((f : P → ℝ) z) ∂μ))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((continuous_integral_entropyTruncation_L1 (μ := μ) n).continuousAt.tendsto.comp hf_k1_tend)
    have hmul_fatou :
        ENNReal.ofReal γ * ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
            (ContinuousLinearMap.inr ℝ V V)
            (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z))
            ∂volume.restrict (Ioo 0 T) ≤
          liminf (fun k => ENNReal.ofReal γ * ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ
            (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
            (fun z => halfSqrtEntropyPrimitive n ((g_k1 k t : P → ℝ) z))
            ∂volume.restrict (Ioo 0 T)) atTop :=
      (mul_le_mul_of_nonneg_left hfatou_k (by positivity)).trans
        (ennreal_mul_liminf_le (by simp) _)
    have hsum_le :
        ENNReal.ofReal (∫ z, entropyTruncation n ((g_t T : P → ℝ) z) ∂μ) +
            ENNReal.ofReal γ * ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
              (ContinuousLinearMap.inr ℝ V V)
              (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z))
              ∂volume.restrict (Ioo 0 T) ≤
          liminf (fun k => ENNReal.ofReal (∫ z, entropyTruncation n ((g_k1 k T : P → ℝ) z) ∂μ) +
            ENNReal.ofReal γ * ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
              (ContinuousLinearMap.inr ℝ V V)
              (fun z => halfSqrtEntropyPrimitive n ((g_k1 k t : P → ℝ) z))
              ∂volume.restrict (Ioo 0 T)) atTop := by
      calc ENNReal.ofReal (∫ z, entropyTruncation n ((g_t T : P → ℝ) z) ∂μ) +
            ENNReal.ofReal γ * ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
              (ContinuousLinearMap.inr ℝ V V)
              (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z))
              ∂volume.restrict (Ioo 0 T)
          ≤ ENNReal.ofReal (∫ z, entropyTruncation n ((g_t T : P → ℝ) z) ∂μ) +
              liminf (fun k => ENNReal.ofReal γ * ∫⁻ t, (4 : ℝ≥0∞) *
                weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
                (ContinuousLinearMap.inr ℝ V V)
                (fun z => halfSqrtEntropyPrimitive n ((g_k1 k t : P → ℝ) z))
                ∂volume.restrict (Ioo 0 T)) atTop := add_le_add le_rfl hmul_fatou
        _ ≤ liminf (fun k => ENNReal.ofReal (∫ z, entropyTruncation n ((g_k1 k T : P → ℝ) z) ∂μ) +
              ENNReal.ofReal γ * ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
                (ContinuousLinearMap.inr ℝ V V)
                (fun z => halfSqrtEntropyPrimitive n ((g_k1 k t : P → ℝ) z))
                ∂volume.restrict (Ioo 0 T)) atTop := ennreal_tendsto_add_liminf_le hT_k_tend
    have hrhs_lim :
        liminf (fun k => ENNReal.ofReal (∫ z, entropyTruncation n ((g_k1 k T : P → ℝ) z) ∂μ) +
            ENNReal.ofReal γ * ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
              (ContinuousLinearMap.inr ℝ V V)
              (fun z => halfSqrtEntropyPrimitive n ((g_k1 k t : P → ℝ) z))
              ∂volume.restrict (Ioo 0 T)) atTop ≤
          ENNReal.ofReal (∫ z, entropyTruncation n ((f : P → ℝ) z) ∂μ) := by
      have hle := liminf_le_liminf (f := atTop) (Eventually.of_forall hk_bd)
      rwa [hf_k_tend_ent.liminf_eq] at hle
    exact hsum_le.trans hrhs_lim
  -- Pass `n → ∞`:
  have hsqrt_mem (t : ℝ) : MemLp (fun z => Real.sqrt ((g_t t : P → ℝ) z)) 2 μ :=
    memLp_sqrt_of_velocityFisher_domain U hZ (g_t t : P → ℝ)
      (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le t hf0)
      ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f).trans hf1)
  let sqrt_g (t : ℝ) : Lp ℝ 2 μ := (hsqrt_mem t).toLp (fun z => Real.sqrt ((g_t t : P → ℝ) z))
  have hsqrt_tend (t : ℝ) :
      Tendsto (fun n => halfSqrtLp_L1 (μ := μ) n (g_t t)) atTop (𝓝 (sqrt_g t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend : Tendsto (fun n => ‖halfSqrtLp_L1 (μ := μ) n (g_t t) - sqrt_g t‖ ^ 2)
        atTop (𝓝 0) := by
      have hint_g : Integrable (fun z => (g_t t : P → ℝ) z) μ :=
        (Lp.memLp (g_t t)).integrable le_rfl
      have hm (n : ℕ) : AEStronglyMeasurable (fun z =>
          (halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z) - Real.sqrt ((g_t t : P → ℝ) z)) ^ 2) μ :=
        (((halfSqrtEntropyPrimitive_contDiff_one n).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (g_t t))).sub
          (Real.continuous_sqrt.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (g_t t)))).pow 2
      have hbd (n : ℕ) : ∀ᵐ z ∂μ,
          ‖(halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z) -
            Real.sqrt ((g_t t : P → ℝ) z)) ^ 2‖ ≤ (g_t t : P → ℝ) z := by
        filter_upwards [langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le t hf0] with z hz
        dsimp only [Pi.zero_apply] at hz
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h0 := halfSqrtEntropyPrimitive_nonneg n ((g_t t : P → ℝ) z)
        have h1 := halfSqrtEntropyPrimitive_le_sqrt n hz
        have h_abs : |halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z) -
            Real.sqrt ((g_t t : P → ℝ) z)| ≤ Real.sqrt ((g_t t : P → ℝ) z) := by
          rw [abs_le]
          constructor <;> linarith [Real.sqrt_nonneg ((g_t t : P → ℝ) z)]
        calc
          (halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z) - Real.sqrt ((g_t t : P → ℝ) z)) ^ 2
            = |halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z) -
                Real.sqrt ((g_t t : P → ℝ) z)| ^ 2 := (sq_abs _).symm
          _ ≤ (Real.sqrt ((g_t t : P → ℝ) z)) ^ 2 :=
              sq_le_sq' (by linarith [abs_nonneg (halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z) -
                Real.sqrt ((g_t t : P → ℝ) z)), Real.sqrt_nonneg ((g_t t : P → ℝ) z)]) h_abs
          _ = (g_t t : P → ℝ) z := Real.sq_sqrt hz
      have hpt : ∀ᵐ z ∂μ, Tendsto (fun n =>
          (halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z) - Real.sqrt ((g_t t : P → ℝ) z)) ^ 2)
          atTop (𝓝 0) := by
        filter_upwards [langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le t hf0] with z hz
        dsimp only [Pi.zero_apply] at hz
        change 0 ≤ (g_t t : P → ℝ) z at hz
        have hl := (halfSqrtEntropyPrimitive_tendsto_sqrt hz).sub
          (tendsto_const_nhds (x := Real.sqrt ((g_t t : P → ℝ) z)))
        simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hl.pow 2
      have hdom := tendsto_integral_of_dominated_convergence
        (fun z => (g_t t : P → ℝ) z) hm hint_g hbd hpt
      simp only [integral_zero] at hdom
      refine hdom.congr fun n => ?_
      have hm1 := memLp_halfSqrtEntropyPrimitive n (g_t t)
      have hm2 := hsqrt_mem t
      exact ((MemLp.toLp_sub hm1 hm2 ▸ norm_toLp_sq_eq_integral_sq (hm1.sub hm2)) : _).symm
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
    refine hsqrt.congr fun n => ?_
    exact Real.sqrt_sq (norm_nonneg _)
  have hlsc_n (t : ℝ) :
      velocityFisherInformation U hZ (g_t t : P → ℝ)
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le t hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f).trans hf1) ≤
        liminf (fun n => (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
          (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z)))
          atTop := by
    have hbase := weakGradientEnergy_gibbs_le_liminf U hU hZ (hsqrt_tend t)
    have heq_n (n : ℕ) :
        weakGradientEnergy μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
          (halfSqrtLp_L1 (μ := μ) n (g_t t) : P → ℝ) =
        weakGradientEnergy μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
          (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z)) :=
      weakGradientEnergy_congr_ae μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
        (hback.ae_le (memLp_halfSqrtEntropyPrimitive n (g_t t)).coeFn_toLp)
    have heq_0 :
        weakGradientEnergy μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
          (sqrt_g t : P → ℝ) =
        weakGradientEnergy μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
          (fun z => Real.sqrt ((g_t t : P → ℝ) z)) :=
      weakGradientEnergy_congr_ae μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
        (hback.ae_le (hsqrt_mem t).coeFn_toLp)
    dsimp only [μ, g_t] at heq_n heq_0 hbase ⊢
    simp_rw [heq_n, heq_0] at hbase
    unfold velocityFisherInformation
    exact (mul_le_mul_of_nonneg_left hbase (by positivity)).trans
      (ennreal_mul_liminf_le (by simp) _)
  have hmeas_n (n : ℕ) : Measurable (fun t =>
      (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
        (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z))) := by
    have hcont_gn : Continuous fun t => halfSqrtLp_L1 (μ := μ) n (g_t t) :=
      (continuous_halfSqrtLp_L1 (μ := μ) n).comp
        (continuous_langevinDensitySemigroupL1_apply U hU hZ hK γ hγ.le f)
    have hmg := (measurable_weakGradientEnergy_gibbs U hU hZ _ hcont_gn).const_mul (4 : ℝ≥0∞)
    have heq_fn : (fun t => (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
          (ContinuousLinearMap.inr ℝ V V) (halfSqrtLp_L1 (μ := μ) n (g_t t) : P → ℝ)) =
        fun t => (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
          (ContinuousLinearMap.inr ℝ V V)
          (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z)) := by
      funext t
      congr 1
      exact weakGradientEnergy_congr_ae μ (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
        (hback.ae_le (memLp_halfSqrtEntropyPrimitive n (g_t t)).coeFn_toLp)
    rwa [← heq_fn]
  have hfatou_n :
      ∫⁻ t, velocityFisherInformation U hZ (g_t t : P → ℝ)
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le t hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f).trans hf1)
          ∂volume.restrict (Ioo 0 T) ≤
        liminf (fun n => ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
          (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z))
          ∂volume.restrict (Ioo 0 T)) atTop := by
    calc
      ∫⁻ t, velocityFisherInformation U hZ (g_t t : P → ℝ)
            (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le t hf0)
            ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f).trans hf1)
            ∂volume.restrict (Ioo 0 T)
        ≤ ∫⁻ t, liminf (fun n => (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
            (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z)))
            atTop ∂volume.restrict (Ioo 0 T) :=
            lintegral_mono fun t => hlsc_n t
      _ ≤ liminf (fun n => ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
            (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z))
            ∂volume.restrict (Ioo 0 T)) atTop :=
            lintegral_liminf_le hmeas_n
  have hT_ent_tend :
      Tendsto (fun n => ENNReal.ofReal (∫ z, entropyTruncation n ((g_t T : P → ℝ) z) ∂μ))
        atTop (𝓝 (klDiv (μ.withDensity (fun z => ENNReal.ofReal ((g_t T : P → ℝ) z))) μ)) :=
    tendsto_ofReal_integral_entropyTruncation
      (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le T hf0)
      ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le T f).trans hf1)
  have hf_ent_tend :
      Tendsto (fun n => ENNReal.ofReal (∫ z, entropyTruncation n ((f : P → ℝ) z) ∂μ))
        atTop (𝓝 (klDiv (μ.withDensity (fun z => ENNReal.ofReal ((f : P → ℝ) z))) μ)) :=
    tendsto_ofReal_integral_entropyTruncation hf0 hf1
  have hmul_fatou_n :
      ENNReal.ofReal γ * ∫⁻ t, velocityFisherInformation U hZ (g_t t : P → ℝ)
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le t hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f).trans hf1)
          ∂volume.restrict (Ioo 0 T) ≤
        liminf (fun n => ENNReal.ofReal γ * ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ
          (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
          (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z))
          ∂volume.restrict (Ioo 0 T)) atTop :=
    (mul_le_mul_of_nonneg_left hfatou_n (by positivity)).trans
      (ennreal_mul_liminf_le (by simp) _)
  have hsum_le_n :
      klDiv (μ.withDensity (fun z => ENNReal.ofReal ((g_t T : P → ℝ) z))) μ +
          ENNReal.ofReal γ * ∫⁻ t, velocityFisherInformation U hZ (g_t t : P → ℝ)
            (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le t hf0)
            ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f).trans hf1)
            ∂volume.restrict (Ioo 0 T) ≤
        liminf (fun n => ENNReal.ofReal (∫ z, entropyTruncation n ((g_t T : P → ℝ) z) ∂μ) +
          ENNReal.ofReal γ * ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
            (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z))
            ∂volume.restrict (Ioo 0 T)) atTop := by
    calc klDiv (μ.withDensity (fun z => ENNReal.ofReal ((g_t T : P → ℝ) z))) μ +
          ENNReal.ofReal γ * ∫⁻ t, velocityFisherInformation U hZ (g_t t : P → ℝ)
            (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le t hf0)
            ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f).trans hf1)
            ∂volume.restrict (Ioo 0 T)
        ≤ klDiv (μ.withDensity (fun z => ENNReal.ofReal ((g_t T : P → ℝ) z))) μ +
            liminf (fun n => ENNReal.ofReal γ * ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ
              (gibbs_prod_ac_volume U hZ) (ContinuousLinearMap.inr ℝ V V)
              (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z))
              ∂volume.restrict (Ioo 0 T)) atTop := add_le_add le_rfl hmul_fatou_n
      _ ≤ liminf (fun n => ENNReal.ofReal (∫ z, entropyTruncation n ((g_t T : P → ℝ) z) ∂μ) +
            ENNReal.ofReal γ * ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
              (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z))
              ∂volume.restrict (Ioo 0 T)) atTop := ennreal_tendsto_add_liminf_le hT_ent_tend
  have hrhs_lim_n :
      liminf (fun n => ENNReal.ofReal (∫ z, entropyTruncation n ((g_t T : P → ℝ) z) ∂μ) +
          ENNReal.ofReal γ * ∫⁻ t, (4 : ℝ≥0∞) * weakGradientEnergy μ (gibbs_prod_ac_volume U hZ)
            (ContinuousLinearMap.inr ℝ V V) (fun z => halfSqrtEntropyPrimitive n ((g_t t : P → ℝ) z))
            ∂volume.restrict (Ioo 0 T)) atTop ≤
        klDiv (μ.withDensity (fun z => ENNReal.ofReal ((f : P → ℝ) z))) μ := by
    have hle := liminf_le_liminf (f := atTop) (Eventually.of_forall hstep_n)
    rwa [hf_ent_tend.liminf_eq] at hle
  exact hsum_le_n.trans hrhs_lim_n

end ResolventAndYosidaEntropy

section SpaceTimeWeakPDE

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

private lemma hasFDerivAt_prodMk_right (t : ℝ) (z : P) :
    HasFDerivAt (fun q : P => (t, q)) (ContinuousLinearMap.inr ℝ ℝ P) z := by
  have h1 := ((ContinuousLinearMap.inr ℝ ℝ P).hasFDerivAt (x := z)).add
    (hasFDerivAt_const (𝕜 := ℝ) (t, (0 : P)) z)
  rw [add_zero] at h1
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun q => by ext <;> simp)

private lemma hasFDerivAt_prodMk_left (s : ℝ) (z : P) :
    HasFDerivAt (fun r : ℝ => (r, z)) (ContinuousLinearMap.inl ℝ ℝ P) s := by
  have h1 := ((ContinuousLinearMap.inl ℝ ℝ P).hasFDerivAt (x := s)).add
    (hasFDerivAt_const (𝕜 := ℝ) ((0 : ℝ), z) s)
  rw [add_zero] at h1
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun r => by ext <;> simp)

private lemma fderiv_prodMk_right {F : Z → ℝ} {t : ℝ} {z : P}
    (hF : DifferentiableAt ℝ F (t, z)) (w : P) :
    fderiv ℝ (fun q : P => F (t, q)) z w = fderiv ℝ F (t, z) (0, w) := by
  have hc : HasFDerivAt (fun q : P => F (t, q))
      ((fderiv ℝ F (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ P)) z :=
    hF.hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z)
  rw [hc.fderiv]
  rfl

private lemma hasDerivAt_time_slice_fderiv
    {F : Z → ℝ} (hF : ContDiff ℝ 2 F) (s : ℝ) (z w : P) :
    HasDerivAt (fun r : ℝ => fderiv ℝ (fun q : P => F (r, q)) z w)
      (fderiv ℝ (fun q : P => fderiv ℝ F (s, q) (1, (0, 0))) z w) s := by
  have hslice (r : ℝ) :
      fderiv ℝ (fun q : P => F (r, q)) z w = fderiv ℝ F (r, z) (0, w) :=
    fderiv_prodMk_right (hF.differentiable (by norm_num) (r, z)) w
  have hder_F : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (s, z)) (s, z) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (s, z)).hasFDerivAt
  have hder_eval : HasFDerivAt (fun p : Z => fderiv ℝ F p (0, w))
      ((fderiv ℝ (fderiv ℝ F) (s, z)).flip (0, w)) (s, z) := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hder_F.clm_apply (hasFDerivAt_const (0, w) (s, z))
  have hcomp_t : HasDerivAt (fun r : ℝ => fderiv ℝ F (r, z) (0, w))
      (fderiv ℝ (fderiv ℝ F) (s, z) (1, (0, 0)) (0, w)) s := by
    have hcomp := (hder_eval.comp s (hasFDerivAt_prodMk_left s z)).hasDerivAt
    exact (hcomp.congr_deriv (by rfl)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hsymm : fderiv ℝ (fderiv ℝ F) (s, z) (1, (0, 0)) (0, w) =
      fderiv ℝ (fderiv ℝ F) (s, z) (0, w) (1, (0, 0)) :=
    ((hF.contDiffAt (x := (s, z))).isSymmSndFDerivAt (by simp)) (1, (0, 0)) (0, w)
  have hder_slice :
      fderiv ℝ (fun q : P => fderiv ℝ F (s, q) (1, (0, 0))) z w =
        fderiv ℝ (fderiv ℝ F) (s, z) (0, w) (1, (0, 0)) := by
    have h1 : HasFDerivAt (fun p : Z => fderiv ℝ F p (1, (0, 0)))
        ((fderiv ℝ (fderiv ℝ F) (s, z)).flip (1, (0, 0))) (s, z) := by
      simpa only [ContinuousLinearMap.comp_zero, zero_add] using
        hder_F.clm_apply (hasFDerivAt_const (1, (0, 0)) (s, z))
    have h2 : HasFDerivAt (fun q : P => fderiv ℝ F (s, q) (1, (0, 0)))
        (((fderiv ℝ (fderiv ℝ F) (s, z)).flip (1, (0, 0))).comp (ContinuousLinearMap.inr ℝ ℝ P)) z :=
      h1.comp z (hasFDerivAt_prodMk_right s z)
    rw [h2.fderiv]
    rfl
  rw [hsymm, ← hder_slice] at hcomp_t
  exact hcomp_t.congr_of_eventuallyEq (Eventually.of_forall hslice)

private lemma hasDerivAt_time_slice_langevinObservableGen
    (U : V → ℝ) (γ : ℝ) {F : Z → ℝ} (hF : ContDiff ℝ ∞ F) (s : ℝ) (z : P) :
    HasDerivAt (fun r : ℝ => langevinObservableGen U γ (fun q => F (r, q)) z)
      (langevinObservableGen U γ (fun q => fderiv ℝ F (s, q) (1, (0, 0))) z) s := by
  let η : P → ℝ := fun q => fderiv ℝ F (s, q) (1, (0, 0))
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by simp)
  have h1 := hasDerivAt_time_slice_fderiv hF2 s z (z.2, -gradient U z.1)
  have h2 := hasDerivAt_time_slice_fderiv hF2 s z (0, z.2)
  have hlap : HasDerivAt (fun r : ℝ => phaseVelLaplacian (fun q => F (r, q)) z)
      (phaseVelLaplacian η z) s := by
    let Fi : Fin d → Z → ℝ := fun i p => fderiv ℝ F p (0, (0, EuclideanSpace.single i (1 : ℝ)))
    have hFi_cd : ∀ i : Fin d, ContDiff ℝ 2 (Fi i) := fun i =>
      (hF.fderiv_right (m := 2) (by simp)).clm_apply contDiff_const
    have hsum : HasDerivAt
        (fun r : ℝ => ∑ i : Fin d, fderiv ℝ (fun q => Fi i (r, q)) z (0, EuclideanSpace.single i (1 : ℝ)))
        (∑ i : Fin d, fderiv ℝ (fun q => fderiv ℝ (Fi i) (s, q) (1, (0, 0))) z
          (0, EuclideanSpace.single i (1 : ℝ))) s :=
      HasDerivAt.fun_sum fun i _ =>
        hasDerivAt_time_slice_fderiv (hFi_cd i) s z (0, EuclideanSpace.single i (1 : ℝ))
    have heq_lhs (r : ℝ) :
        (∑ i : Fin d, fderiv ℝ (fun q => Fi i (r, q)) z (0, EuclideanSpace.single i (1 : ℝ))) =
          phaseVelLaplacian (fun q => F (r, q)) z := by
      dsimp only [phaseVelLaplacian]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2; funext q
      exact (fderiv_prodMk_right (hF.differentiable (by simp) (r, q)) _).symm
    have heq_rhs :
        (∑ i : Fin d, fderiv ℝ (fun q => fderiv ℝ (Fi i) (s, q) (1, (0, 0))) z
            (0, EuclideanSpace.single i (1 : ℝ))) = phaseVelLaplacian η z := by
      dsimp only [phaseVelLaplacian]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2; funext q
      have hder_F : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (s, q)) (s, q) :=
        ((hF.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero (s, q)).hasFDerivAt
      have hFi_eq : fderiv ℝ (Fi i) (s, q) (1, (0, 0)) =
          fderiv ℝ (fderiv ℝ F) (s, q) (1, (0, 0)) (0, (0, EuclideanSpace.single i (1 : ℝ))) := by
        have hcomp : HasFDerivAt (Fi i)
            ((fderiv ℝ (fderiv ℝ F) (s, q)).flip (0, (0, EuclideanSpace.single i (1 : ℝ)))) (s, q) := by
          simpa only [ContinuousLinearMap.comp_zero, zero_add] using
            hder_F.clm_apply (hasFDerivAt_const (0, (0, EuclideanSpace.single i (1 : ℝ))) (s, q))
        rw [hcomp.fderiv]; rfl
      have hη_eq : fderiv ℝ η q (0, EuclideanSpace.single i (1 : ℝ)) =
          fderiv ℝ (fderiv ℝ F) (s, q) (0, (0, EuclideanSpace.single i (1 : ℝ))) (1, (0, 0)) := by
        have h_p : HasFDerivAt (fun p : Z => fderiv ℝ F p (1, (0, 0)))
            ((fderiv ℝ (fderiv ℝ F) (s, q)).flip (1, (0, 0))) (s, q) := by
          simpa only [ContinuousLinearMap.comp_zero, zero_add] using
            hder_F.clm_apply (hasFDerivAt_const (1, (0, 0)) (s, q))
        have h_q : HasFDerivAt η
            (((fderiv ℝ (fderiv ℝ F) (s, q)).flip (1, (0, 0))).comp
              (ContinuousLinearMap.inr ℝ ℝ P)) q :=
          h_p.comp q (hasFDerivAt_prodMk_right s q)
        rw [h_q.fderiv]; rfl
      rw [hFi_eq, hη_eq]
      exact ((hF.contDiffAt (x := (s, q))).isSymmSndFDerivAt (by simp)) (1, (0, 0))
        (0, (0, EuclideanSpace.single i (1 : ℝ)))
    rw [heq_rhs] at hsum
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun r => (heq_lhs r).symm)
  exact h1.add ((hlap.sub h2).const_mul γ)

/-- Space-time weak Langevin Fokker--Planck identity for `langevinProbabilityCurve` on `(0, T) × P`. -/
theorem langevinDensitySemigroupL1_spacetime_weak_pde
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (γ : ℝ) (hγ : 0 ≤ γ) {T : ℝ} (hT : 0 ≤ T)
    (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hf0 : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)] (f : P → ℝ))
    (hf1 : (∫ z, (f : P → ℝ) z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let ν := langevinProbabilityCurve U hU hZ hK γ hγ hT f hf0 hf1
    let κ := probabilityCurveKernel hT ν
    let f_joint : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : Z → ℝ := fun p => w p.2 * f_joint p
    let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    ∀ φ : 𝓓(Ω, ℝ),
      (∫ p in Ω, ρ p *
        (fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1 + 0)) +
          γ * (velocityLaplacian φ p - fderiv ℝ φ p (0, (0, p.2.2))))) = 0 := by
  intro μ ν κ f_joint w ρ Ω φ
  rcases hT.eq_or_lt with rfl | hT_pos
  · have hΩ_empty : (Ω : Set Z) = ∅ := by simp [Ω]
    simp [hΩ_empty]
  let τ : Measure ℝ := volume.restrict (Ioo 0 T)
  have : IsFiniteMeasure τ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let g : Icc (0 : ℝ) T → P → ℝ := fun s z =>
    (langevinDensitySemigroupL1 U hU hZ hK γ hγ s.1 f : P → ℝ) z
  have hg0 : ∀ s : Icc (0 : ℝ) T, 0 ≤ᵐ[μ] g s := fun s =>
    langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ s.1 hf0
  have hmass : ∀ s : Icc (0 : ℝ) T, (∫ z, g s z ∂μ) = 1 := fun s => by
    dsimp only [g]
    rw [integral_langevinDensitySemigroupL1, hf1]
  have hν : ∀ s : Icc (0 : ℝ) T,
      (ν s : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (g s z)) := fun s =>
    langevinProbabilityCurve_apply_coe U hU hZ hK γ hγ hT f hf0 hf1 s
  have hrn := narrow_curve_joint_density hT ν μ g hg0 hmass hν
  change Measurable f_joint ∧ (∀ p, 0 ≤ f_joint p) ∧
    (∀ t, Integrable (fun z => f_joint (t, z)) μ ∧ (∫ z, f_joint (t, z) ∂μ) = 1 ∧
      μ.withDensity (fun z => ENNReal.ofReal (f_joint (t, z))) = κ t) ∧
    ∀ s : Icc 0 T, (fun z => f_joint (s.1, z)) =ᵐ[μ] g s at hrn
  have hdensity := narrow_gibbs_curve_joint_lebesgue_density hT τ U hU hZ ν g hg0 hmass hν
  have hρ_int : Integrable ρ (τ.prod volume) := hdensity.2.2.2.2.1
  have hρ_nn : ∀ p, 0 ≤ ρ p := hdensity.2.1
  have hμ_eq : μ = volume.withDensity (fun z => ENNReal.ofReal (w z)) :=
    gibbs_prod_stdGaussian_eq_withDensity U hZ
  have hw_cont : Continuous w := (contDiff_gibbs_phase_density U hU).continuous
  have hw0 : ∀ z, 0 < w z := gibbs_phase_density_pos U hZ
  have hΩ_vol : volume.restrict (Ω : Set Z) = τ.prod volume := by
    change (volume.prod volume).restrict (Ioo 0 T ×ˢ (univ : Set P)) =
      (volume.restrict (Ioo 0 T)).prod volume
    rw [Measure.restrict_prod_eq_prod_univ]
  let g_t : ℝ → Lp ℝ 1 μ := fun s => langevinDensitySemigroupL1 U hU hZ hK γ hγ s f
  have hagree_Icc : ∀ s ∈ Icc (0 : ℝ) T, (fun z => f_joint (s, z)) =ᵐ[μ] (g_t s : P → ℝ) := fun s hs =>
    hrn.2.2.2 ⟨s, hs⟩
  let η : ℝ → P → ℝ := fun s q => fderiv ℝ (φ : Z → ℝ) (s, q) (1, (0, 0))
  let Φ_x : ℝ → P → ℝ := fun r z => langevinObservableGen U γ (fun q => φ (r, q)) z
  let Φ_η : ℝ → P → ℝ := fun s z => langevinObservableGen U γ (η s) z
  have hK_supp : IsCompact (tsupport (φ : Z → ℝ)) := φ.hasCompactSupport.isCompact
  let K_P : Set P := Prod.snd '' tsupport (φ : Z → ℝ)
  have hKP_comp : IsCompact K_P := hK_supp.image continuous_snd
  have hKP_closed : IsClosed K_P := hKP_comp.isClosed
  have h_vanish_KP {s : ℝ} {q : P} (hq : q ∉ K_P) :
      ∀ᶠ p in 𝓝 (s, q), (φ : Z → ℝ) p = 0 := by
    filter_upwards [(isOpen_univ.prod hKP_closed.isOpen_compl).mem_nhds
        (Set.mem_prod.mpr ⟨trivial, hq⟩)] with p hp
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact hp.2 ⟨p, hmem, rfl⟩
  have hη_zero {s : ℝ} {q : P} (hq : q ∉ K_P) : η s q = 0 := by
    have hev : (φ : Z → ℝ) =ᶠ[𝓝 (s, q)] 0 := h_vanish_KP (s := s) (q := q) hq
    dsimp only [η]
    rw [hev.fderiv_eq]
    simp
  have hη_vanish_time {s : ℝ} (hs : s ∉ Ioo 0 T) (q : P) : η s q = 0 := by
    have hev : (φ : Z → ℝ) =ᶠ[𝓝 (s, q)] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun hm => hs (φ.tsupport_subset hm).1
    dsimp only [η]
    rw [hev.fderiv_eq]
    simp
  have hφ_end_zero : ∀ s ∈ ({(0 : ℝ), T} : Set ℝ), ∀ q : P, (φ : Z → ℝ) (s, q) = 0 := fun s hs q =>
    image_eq_zero_of_notMem_tsupport fun hm => by
      have hsIoo : s ∈ Ioo 0 T := (φ.tsupport_subset hm).1
      rcases hs with rfl | rfl <;> linarith [hsIoo.1, hsIoo.2]
  have hη_cd (s : ℝ) : ContDiff ℝ ∞ (η s) :=
    ((φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const).comp
      (contDiff_const.prodMk contDiff_id)
  have hη_supp (s : ℝ) : HasCompactSupport (η s) :=
    HasCompactSupport.of_support_subset_isCompact hKP_comp fun q hq =>
      by_contra fun hnt => hq (hη_zero hnt)
  have hη_joint_cont : Continuous (fun p : Z => η p.1 p.2) :=
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨M₁, hM₁⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hKP_comp).bddAbove_image
    hη_joint_cont.norm.continuousOn
  have hη_bd : ∀ s ∈ Icc (0 : ℝ) T, ∀ q : P, |η s q| ≤ max M₁ 0 := fun s hs q => by
    by_cases hq : q ∈ K_P
    · have h0 : ‖η s q‖ ≤ M₁ := hM₁ ⟨(s, q), ⟨hs, hq⟩, rfl⟩
      rw [Real.norm_eq_abs] at h0
      exact h0.trans (le_max_left _ _)
    · rw [hη_zero hq, abs_zero]
      exact le_max_right _ _
  have hη_bd_all (s : ℝ) (q : P) : |η s q| ≤ max M₁ 0 := by
    by_cases hs : s ∈ Ioo 0 T
    · exact hη_bd s (Ioo_subset_Icc_self hs) q
    · rw [hη_vanish_time hs q, abs_zero]
      exact le_max_right _ _
  have hgradU_cont : Continuous (gradient U) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hU.continuous_fderiv (by simp))
  have hΦ_η_joint_cont : Continuous (fun p : Z => Φ_η p.1 p.2) := by
    have hη_cd_all : ContDiff ℝ ∞ (fun q : Z => η q.1 q.2) :=
      (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
    have h1 : Continuous (fun p : Z => fderiv ℝ (η p.1) p.2 (p.2.2, -gradient U p.2.1)) := by
      have heq : (fun p : Z => fderiv ℝ (η p.1) p.2 (p.2.2, -gradient U p.2.1)) =
          fun p : Z => fderiv ℝ (fun q => η q.1 q.2) p (0, (p.2.2, -gradient U p.2.1)) := funext fun p =>
        fderiv_prodMk_right (hη_cd_all.differentiable (by simp) p) (p.2.2, -gradient U p.2.1)
      rw [heq]
      exact (hη_cd_all.continuous_fderiv (by simp)).clm_apply
        (continuous_const.prodMk (continuous_snd.snd.prodMk (hgradU_cont.comp continuous_snd.fst).neg))
    have h2 : Continuous (fun p : Z => fderiv ℝ (η p.1) p.2 (0, p.2.2)) := by
      have heq : (fun p : Z => fderiv ℝ (η p.1) p.2 (0, p.2.2)) =
          fun p : Z => fderiv ℝ (fun q => η q.1 q.2) p (0, (0, p.2.2)) := funext fun p =>
        fderiv_prodMk_right (hη_cd_all.differentiable (by simp) p) (0, p.2.2)
      rw [heq]
      exact (hη_cd_all.continuous_fderiv (by simp)).clm_apply
        (continuous_const.prodMk (continuous_const.prodMk continuous_snd.snd))
    have hlap : Continuous (fun p : Z => phaseVelLaplacian (η p.1) p.2) := by
      have heq : (fun p : Z => phaseVelLaplacian (η p.1) p.2) =
          ∑ i : Fin d, fun p : Z =>
            fderiv ℝ (fun q : Z => fderiv ℝ (fun q' : Z => η q'.1 q'.2) q
              (0, (0, EuclideanSpace.single i (1 : ℝ)))) p (0, (0, EuclideanSpace.single i (1 : ℝ))) := by
        funext p; dsimp only [phaseVelLaplacian]; simp only [Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hslice_eq : (fun q : P => fderiv ℝ (η p.1) q (0, EuclideanSpace.single i (1 : ℝ))) =
            fun q : P => fderiv ℝ (fun q' : Z => η q'.1 q'.2) (p.1, q)
              (0, (0, EuclideanSpace.single i (1 : ℝ))) := funext fun q =>
          fderiv_prodMk_right (hη_cd_all.differentiable (by simp) (p.1, q))
            (0, EuclideanSpace.single i (1 : ℝ))
        rw [hslice_eq]
        have h_cd : ContDiff ℝ ∞ (fun q' : Z =>
            fderiv ℝ (fun r' : Z => η r'.1 r'.2) q' (0, (0, EuclideanSpace.single i (1 : ℝ)))) :=
          (hη_cd_all.fderiv_right (by simp)).clm_apply contDiff_const
        exact fderiv_prodMk_right (h_cd.differentiable (by simp) p)
          (0, EuclideanSpace.single i (1 : ℝ))
      rw [heq]
      refine Finset.sum_induction _ (fun (fn : Z → ℝ) => Continuous fn)
        (fun _ _ ha hb => ha.add hb) continuous_const fun i _ => ?_
      have h_cd : ContDiff ℝ ∞ (fun q' : Z =>
          fderiv ℝ (fun r' : Z => η r'.1 r'.2) q' (0, (0, EuclideanSpace.single i (1 : ℝ)))) :=
        (hη_cd_all.fderiv_right (by simp)).clm_apply contDiff_const
      exact (h_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    exact h1.add (continuous_const.mul (hlap.sub h2))
  have hΦ_η_zero {s : ℝ} {q : P} (hq : q ∉ K_P) : Φ_η s q = 0 := by
    have hev : η s =ᶠ[𝓝 q] 0 := by
      filter_upwards [hKP_closed.isOpen_compl.mem_nhds hq] with q' hq'
      exact hη_zero hq'
    dsimp only [Φ_η, langevinObservableGen, langevinTransportOp, langevinOUOp, phaseVelLaplacian]
    have hfd0 : fderiv ℝ (η s) q = 0 := by rw [hev.fderiv_eq]; simp
    have hsum0 : (∑ i : Fin d, fderiv ℝ (fun q' : P => fderiv ℝ (η s) q'
        (0, EuclideanSpace.single i (1 : ℝ))) q (0, EuclideanSpace.single i (1 : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hsub : (fun q' : P => fderiv ℝ (η s) q' (0, EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 q] 0 :=
        (hev.fderiv (𝕜 := ℝ)).mono fun q' hq' => by simp [hq']
      rw [hsub.fderiv_eq]; simp
    simp [hfd0, hsum0]
  have hΦ_η_vanish_time {s : ℝ} (hs : s ∉ Ioo 0 T) (q : P) : Φ_η s q = 0 := by
    have h0 : η s = fun _ : P => (0 : ℝ) := funext fun q' => hη_vanish_time hs q'
    dsimp only [Φ_η, langevinObservableGen, langevinTransportOp, langevinOUOp, phaseVelLaplacian]
    rw [h0]
    simp
  obtain ⟨M₂, hM₂⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hKP_comp).bddAbove_image
    hΦ_η_joint_cont.norm.continuousOn
  have hΦ_η_bd : ∀ s ∈ Icc (0 : ℝ) T, ∀ q : P, |Φ_η s q| ≤ max M₂ 0 := fun s hs q => by
    by_cases hq : q ∈ K_P
    · have h0 : ‖Φ_η s q‖ ≤ M₂ := hM₂ ⟨(s, q), ⟨hs, hq⟩, rfl⟩
      rw [Real.norm_eq_abs] at h0
      exact h0.trans (le_max_left _ _)
    · rw [hΦ_η_zero hq, abs_zero]
      exact le_max_right _ _
  have hΦ_η_bd_all (s : ℝ) (q : P) : |Φ_η s q| ≤ max M₂ 0 := by
    by_cases hs : s ∈ Ioo 0 T
    · exact hΦ_η_bd s (Ioo_subset_Icc_self hs) q
    · rw [hΦ_η_vanish_time hs q, abs_zero]
      exact le_max_right _ _
  have hΦ_x_joint_cont : Continuous (fun p : Z => Φ_x p.1 p.2) := by
    have h1 : Continuous (fun p : Z => fderiv ℝ (fun q => φ (p.1, q)) p.2 (p.2.2, -gradient U p.2.1)) := by
      have heq : (fun p : Z => fderiv ℝ (fun q => φ (p.1, q)) p.2 (p.2.2, -gradient U p.2.1)) =
          fun p : Z => fderiv ℝ (φ : Z → ℝ) p (0, (p.2.2, -gradient U p.2.1)) := funext fun p =>
        fderiv_prodMk_right (φ.contDiff.differentiable (by simp) p) (p.2.2, -gradient U p.2.1)
      rw [heq]
      exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply
        (continuous_const.prodMk (continuous_snd.snd.prodMk (hgradU_cont.comp continuous_snd.fst).neg))
    have h2 : Continuous (fun p : Z => fderiv ℝ (fun q => φ (p.1, q)) p.2 (0, p.2.2)) := by
      have heq : (fun p : Z => fderiv ℝ (fun q => φ (p.1, q)) p.2 (0, p.2.2)) =
          fun p : Z => fderiv ℝ (φ : Z → ℝ) p (0, (0, p.2.2)) := funext fun p =>
        fderiv_prodMk_right (φ.contDiff.differentiable (by simp) p) (0, p.2.2)
      rw [heq]
      exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply
        (continuous_const.prodMk (continuous_const.prodMk continuous_snd.snd))
    have hlap : Continuous (fun p : Z => phaseVelLaplacian (fun q => φ (p.1, q)) p.2) := by
      simp_rw [phaseVelLaplacian_time_slice (φ.contDiff.of_le (by simp))]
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
    exact h1.add (continuous_const.mul (hlap.sub h2))
  have hΦ_x_supp : HasCompactSupport (fun p : Z => Φ_x p.1 p.2) :=
    HasCompactSupport.of_support_subset_isCompact hK_supp fun p hp => by
      by_contra hnt
      have hev := notMem_tsupport_iff_eventuallyEq.mp hnt
      have hev_P : (fun q => φ (p.1, q)) =ᶠ[𝓝 p.2] 0 :=
        hev.comp_tendsto ((continuous_const.prodMk continuous_id).continuousAt (x := p.2))
      dsimp only [Φ_x, langevinObservableGen, langevinTransportOp, langevinOUOp, phaseVelLaplacian] at hp
      have hfd0 : fderiv ℝ (fun q => φ (p.1, q)) p.2 = 0 := by rw [hev_P.fderiv_eq]; simp
      have hsum0 : (∑ i : Fin d, fderiv ℝ (fun q' : P => fderiv ℝ (fun q => φ (p.1, q)) q'
          (0, EuclideanSpace.single i (1 : ℝ))) p.2 (0, EuclideanSpace.single i (1 : ℝ))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hsub : (fun q' : P => fderiv ℝ (fun q => φ (p.1, q)) q'
            (0, EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 p.2] 0 :=
          (hev_P.fderiv (𝕜 := ℝ)).mono fun q' hq' => by simp [hq']
        rw [hsub.fderiv_eq]; simp
      simp [hfd0, hsum0] at hp
  obtain ⟨M₀, hM₀⟩ := hΦ_x_supp.exists_bound_of_continuous hΦ_x_joint_cont
  have h_joint_μ {G : Z → ℝ} (hG_cont : Continuous G) {M : ℝ} (hM : 0 ≤ M)
      (hG_bd : ∀ r ∈ Ioo (0 : ℝ) T, ∀ z : P, |G (r, z)| ≤ M) :
      Integrable (fun p : Z => ρ p * G p) (τ.prod volume) ∧
      (∫ p : Z, ρ p * G p ∂(τ.prod volume)) =
        ∫ r in (0 : ℝ)..T, ∫ z, (g_t r : P → ℝ) z * G (r, z) ∂μ := by
    have hint_ρG : Integrable (fun p : Z => ρ p * G p) (τ.prod volume) := by
      refine (hρ_int.norm.const_mul M).mono'
        (hρ_int.aestronglyMeasurable.mul hG_cont.aestronglyMeasurable) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
        with p hp
      rw [norm_mul, Real.norm_eq_abs (G p), mul_comm M _]
      exact mul_le_mul_of_nonneg_left (hG_bd p.1 hp p.2) (norm_nonneg (ρ p))
    refine ⟨hint_ρG, ?_⟩
    rw [integral_prod _ hint_ρG]
    have hcongr : (fun r : ℝ => ∫ z : P, ρ (r, z) * G (r, z) ∂volume) =ᵐ[τ]
        fun r : ℝ => ∫ z : P, (g_t r : P → ℝ) z * G (r, z) ∂μ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have h_slice : (∫ z : P, ρ (r, z) * G (r, z) ∂volume) =
          ∫ z : P, f_joint (r, z) * G (r, z) ∂μ := by
        rw [hμ_eq, integral_withDensity_eq_integral_toReal_smul
          hw_cont.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only [ρ]
        rw [ENNReal.toReal_ofReal (hw0 z).le, smul_eq_mul]
        ring
      rw [h_slice]
      refine integral_congr_ae ?_
      filter_upwards [hagree_Icc r (Ioo_subset_Icc_self hr)] with z hz
      rw [hz]
    rw [integral_congr_ae hcongr]
    dsimp only [τ]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT_pos.le]
  have hpart1 := h_joint_μ hη_joint_cont (le_max_right M₁ 0) fun r _ => hη_bd_all r
  have hpart2 := h_joint_μ hΦ_x_joint_cont (le_max_right M₀ 0) fun r _ z =>
    (Real.norm_eq_abs (Φ_x r z) ▸ hM₀ (r, z)).trans (le_max_left _ _)
  have hsplit_eq : (∫ p in (Ω : Set Z), ρ p *
        (fderiv ℝ φ p (1, (p.2.2, -gradient U p.2.1 + 0)) +
          γ * (velocityLaplacian φ p - fderiv ℝ φ p (0, (0, p.2.2))))) =
      (∫ p : Z, ρ p * η p.1 p.2 ∂(τ.prod volume)) +
        ∫ p : Z, ρ p * Φ_x p.1 p.2 ∂(τ.prod volume) := by
    rw [hΩ_vol, ← integral_add hpart1.1 hpart2.1]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [add_zero]
    have hadd_fderiv : fderiv ℝ (φ : Z → ℝ) p (1, (p.2.2, -gradient U p.2.1)) =
        η p.1 p.2 + fderiv ℝ (fun q => φ (p.1, q)) p.2 (p.2.2, -gradient U p.2.1) := by
      have hvec : ((1 : ℝ), (p.2.2, -gradient U p.2.1)) =
          ((1 : ℝ), ((0 : V), (0 : V))) + ((0 : ℝ), (p.2.2, -gradient U p.2.1)) := by
        ext <;> simp
      rw [hvec, (fderiv ℝ (φ : Z → ℝ) p).map_add]
      congr 1
      exact (fderiv_prodMk_right (φ.contDiff.differentiable (by simp) p)
        (p.2.2, -gradient U p.2.1)).symm
    have hlap_eq : velocityLaplacian (φ : Z → ℝ) p - fderiv ℝ (φ : Z → ℝ) p (0, (0, p.2.2)) =
        phaseVelLaplacian (fun q => φ (p.1, q)) p.2 -
          fderiv ℝ (fun q => φ (p.1, q)) p.2 (0, p.2.2) := by
      rw [phaseVelLaplacian_time_slice (φ.contDiff.of_le (by simp)) p.1 p.2]
      congr 1
      exact (fderiv_prodMk_right (φ.contDiff.differentiable (by simp) p) (0, p.2.2)).symm
    dsimp only [Φ_x, langevinObservableGen, langevinTransportOp, langevinOUOp]
    rw [hadd_fderiv, hlap_eq]
    ring
  rw [hsplit_eq, hpart1.2, hpart2.2]
  have hpde_slice (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      (∫ z, (g_t s : P → ℝ) z * η s z ∂μ) =
        (∫ z, (f : P → ℝ) z * η s z ∂μ) +
          ∫ r in (0 : ℝ)..s, ∫ z, (g_t r : P → ℝ) z * Φ_η s z ∂μ := by
    have hweak := langevinDensitySemigroupL1_weak_pde U hU hZ hK γ hγ f (hη_cd s) (hη_supp s) hs.1
    linarith
  let F₁ : ℝ → ℝ := fun s => ∫ z, (f : P → ℝ) z * η s z ∂μ
  let F₂ : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, ∫ z, (g_t r : P → ℝ) z * Φ_η s z ∂μ
  have hF₁_int : IntervalIntegrable F₁ volume 0 T := by
    have hF₁_cont : Continuous F₁ := by
      refine continuous_iff_continuousAt.mpr fun s₀ => ?_
      refine tendsto_integral_filter_of_dominated_convergence
        (fun z => max M₁ 0 * |(f : P → ℝ) z|)
        (Eventually.of_forall fun s => ((Lp.aestronglyMeasurable f).mul
          ((hη_cd s).continuous.aestronglyMeasurable)))
        (Eventually.of_forall fun s => Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, mul_comm (max M₁ 0) _]
          exact mul_le_mul_of_nonneg_left (hη_bd_all s z) (abs_nonneg _))
        ((Lp.memLp f).integrable (by norm_num) |>.norm.const_mul _)
        (Eventually.of_forall fun z => by
          have hc : Tendsto (fun s => η s z) (𝓝 s₀) (𝓝 (η s₀ z)) :=
            (hη_joint_cont.comp (continuous_id.prodMk continuous_const)).tendsto s₀
          exact hc.const_mul ((f : P → ℝ) z))
    exact hF₁_cont.intervalIntegrable (μ := volume) 0 T
  have hF₁_zero : (∫ s in (0 : ℝ)..T, F₁ s) = 0 := by
    have hint_F₁ : Integrable (fun p : ℝ × P => (f : P → ℝ) p.2 * η p.1 p.2) (τ.prod μ) := by
      have hm : AEStronglyMeasurable (fun p : ℝ × P => (f : P → ℝ) p.2 * η p.1 p.2) (τ.prod μ) :=
        ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
          hη_joint_cont.aestronglyMeasurable
      have hdom : Integrable (fun p : ℝ × P => max M₁ 0 * ‖(f : P → ℝ) p.2‖) (τ.prod μ) := by
        refine (integrable_prod_iff
          (((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd).norm.const_mul (max M₁ 0))).mpr ?_
        refine ⟨Eventually.of_forall fun _ =>
            ((Lp.memLp f).integrable (by norm_num)).norm.const_mul _, ?_⟩
        refine (integrable_const (∫ z : P, max M₁ 0 * ‖(f : P → ℝ) z‖ ∂μ)).congr
          (Eventually.of_forall fun _ => ?_)
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        exact (Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (norm_nonneg _))).symm
      refine hdom.mono' hm (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max M₁ 0) _]
      exact mul_le_mul_of_nonneg_left (hη_bd_all p.1 p.2) (abs_nonneg _)
    rw [intervalIntegral.integral_of_le hT_pos.le, integral_Ioc_eq_integral_Ioo]
    change ∫ s, F₁ s ∂τ = 0
    have hF₁_eq : (∫ s, F₁ s ∂τ) = ∫ z, ∫ s, (f : P → ℝ) z * η s z ∂τ ∂μ :=
      integral_integral_swap hint_F₁
    rw [hF₁_eq]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    dsimp only [Pi.zero_apply]
    rw [integral_const_mul]
    have hftc : (∫ s, η s z ∂τ) = (φ : Z → ℝ) (T, z) - (φ : Z → ℝ) (0, z) := by
      change (∫ s in Ioo 0 T, η s z) = _
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT_pos.le]
      have hcont_ηz : Continuous fun s : ℝ => η s z :=
        hη_joint_cont.comp (continuous_id.prodMk continuous_const)
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => (φ : Z → ℝ) (s, z))
        (fun s _ => ?_) (hcont_ηz.intervalIntegrable (μ := volume) 0 T)
      have hcomp : HasFDerivAt (fun r : ℝ => (φ : Z → ℝ) (r, z))
          ((fderiv ℝ (φ : Z → ℝ) (s, z)).comp (ContinuousLinearMap.inl ℝ ℝ P)) s :=
        (φ.contDiff.differentiable (by simp) (s, z)).hasFDerivAt.comp s (hasFDerivAt_prodMk_left s z)
      convert hcomp.hasDerivAt using 1
      rfl
    rw [hftc, hφ_end_zero T (by simp) z, hφ_end_zero 0 (by simp) z, sub_self, mul_zero]
  let K₃ : ℝ × ℝ × P → ℝ := fun x =>
    if x.2.1 < x.1 then f_joint (x.2.1, x.2.2) * Φ_η x.1 x.2.2 else 0
  have hint_f_triple : Integrable (fun x : ℝ × ℝ × P => max M₂ 0 * f_joint (x.2.1, x.2.2))
      (τ.prod (τ.prod μ)) := by
    have hm_f : Measurable (fun x : ℝ × ℝ × P => max M₂ 0 * f_joint (x.2.1, x.2.2)) :=
      measurable_const.mul (hrn.1.comp (measurable_snd.fst.prodMk measurable_snd.snd))
    refine (lintegral_ofReal_ne_top_iff_integrable hm_f.aestronglyMeasurable
      (Eventually.of_forall fun x => mul_nonneg (le_max_right _ _) (hrn.2.1 _))).mp ?_
    rw [lintegral_prod _ hm_f.ennreal_ofReal.aemeasurable]
    have hinner : (∫⁻ p : ℝ × P, ENNReal.ofReal (max M₂ 0 * f_joint (p.1, p.2)) ∂(τ.prod μ)) =
        ENNReal.ofReal (max M₂ 0) * τ univ := by
      have hm_rz : Measurable (fun p : ℝ × P => ENNReal.ofReal (max M₂ 0 * f_joint p)) :=
        (measurable_const.mul hrn.1).ennreal_ofReal
      rw [lintegral_prod _ hm_rz.aemeasurable]
      have h_row (r : ℝ) : (∫⁻ z, ENNReal.ofReal (max M₂ 0 * f_joint (r, z)) ∂μ) =
          ENNReal.ofReal (max M₂ 0) := by
        have hpt (z : P) : ENNReal.ofReal (max M₂ 0 * f_joint (r, z)) =
            ENNReal.ofReal (max M₂ 0) * ENNReal.ofReal (f_joint (r, z)) :=
          ENNReal.ofReal_mul (le_max_right _ _)
        have hm_row : Measurable (fun z : P => ENNReal.ofReal (f_joint (r, z))) :=
          (hrn.1.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
        simp_rw [hpt]
        rw [lintegral_const_mul _ hm_row]
        have h1 : (∫⁻ z, ENNReal.ofReal (f_joint (r, z)) ∂μ) = 1 := by
          have hint1 := (hrn.2.2.1 r).1
          have hmass1 := (hrn.2.2.1 r).2.1
          rw [← ENNReal.ofReal_one, ← hmass1,
            ofReal_integral_eq_lintegral_ofReal hint1 (Eventually.of_forall fun z => hrn.2.1 (r, z))]
        rw [h1, mul_one]
      simp_rw [h_row]
      rw [lintegral_const, mul_comm]
    rw [lintegral_congr fun _ => hinner, lintegral_const]
    exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top τ univ))
      (measure_lt_top τ univ)).ne
  have hint_K₃ : Integrable K₃ (τ.prod (τ.prod μ)) := by
    have hm_K₃ : Measurable K₃ :=
      Measurable.ite (measurableSet_lt measurable_snd.fst measurable_fst)
        ((hrn.1.comp (measurable_snd.fst.prodMk measurable_snd.snd)).mul
          (hΦ_η_joint_cont.measurable.comp (measurable_fst.prodMk measurable_snd.snd)))
        measurable_const
    refine hint_f_triple.mono' hm_K₃.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    dsimp only [K₃]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hrn.2.1 _), mul_comm (max M₂ 0) _]
      exact mul_le_mul_of_nonneg_left (hΦ_η_bd_all _ _) (hrn.2.1 _)
    · rw [norm_zero]
      exact mul_nonneg (le_max_right _ _) (hrn.2.1 _)
  have hF₂_eq_int (s : ℝ) (hs : s ∈ Ioo 0 T) :
      F₂ s = ∫ p : ℝ × P, K₃ (s, p) ∂(τ.prod μ) := by
    dsimp only [F₂]
    rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
    have hcongr_r : (fun r : ℝ => ∫ z, (g_t r : P → ℝ) z * Φ_η s z ∂μ) =ᵐ[volume.restrict (Ioo 0 s)]
        fun r : ℝ => ∫ z, f_joint (r, z) * Φ_η s z ∂μ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      refine integral_congr_ae ?_
      filter_upwards [hagree_Icc r ⟨hr.1.le, hr.2.le.trans hs.2.le⟩] with z hz
      rw [hz]
    rw [integral_congr_ae hcongr_r]
    have h_ind : (∫ r in Ioo 0 s, ∫ z, f_joint (r, z) * Φ_η s z ∂μ) =
        ∫ r in Ioo 0 T, if r < s then ∫ z, f_joint (r, z) * Φ_η s z ∂μ else 0 := by
      have hset : Ioo 0 s = Iio s ∩ Ioo 0 T := by
        ext r; simp only [mem_inter_iff, mem_Ioo, mem_Iio]; constructor
        · rintro ⟨hr0, hrs⟩; exact ⟨hrs, hr0, hrs.trans hs.2⟩
        · rintro ⟨hrs, hr0, _⟩; exact ⟨hr0, hrs⟩
      rw [hset, ← Measure.restrict_restrict measurableSet_Iio,
        ← integral_indicator measurableSet_Iio]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp only [Set.indicator_apply, Set.mem_Iio]
    rw [h_ind]
    change (∫ r : ℝ, (if r < s then ∫ z, f_joint (r, z) * Φ_η s z ∂μ else 0) ∂τ) = _
    have hint_slice : Integrable (fun p : ℝ × P => K₃ (s, p)) (τ.prod μ) := by
      have hm_s : Measurable (fun p : ℝ × P => K₃ (s, p)) :=
        Measurable.ite (measurableSet_lt measurable_fst measurable_const)
          ((hrn.1.comp (measurable_fst.prodMk measurable_snd)).mul
            (hΦ_η_joint_cont.measurable.comp (measurable_const.prodMk measurable_snd)))
          measurable_const
      have hdom_s : Integrable (fun p : ℝ × P => max M₂ 0 * f_joint (p.1, p.2)) (τ.prod μ) := by
        have hm_f : Measurable (fun p : ℝ × P => max M₂ 0 * f_joint p) := measurable_const.mul hrn.1
        refine (lintegral_ofReal_ne_top_iff_integrable hm_f.aestronglyMeasurable
          (Eventually.of_forall fun p => mul_nonneg (le_max_right _ _) (hrn.2.1 _))).mp ?_
        rw [lintegral_prod _ hm_f.ennreal_ofReal.aemeasurable]
        have h_row (r : ℝ) : (∫⁻ z, ENNReal.ofReal (max M₂ 0 * f_joint (r, z)) ∂μ) =
            ENNReal.ofReal (max M₂ 0) := by
          have hpt (z : P) : ENNReal.ofReal (max M₂ 0 * f_joint (r, z)) =
              ENNReal.ofReal (max M₂ 0) * ENNReal.ofReal (f_joint (r, z)) :=
            ENNReal.ofReal_mul (le_max_right _ _)
          have hm_row : Measurable (fun z : P => ENNReal.ofReal (f_joint (r, z))) :=
            (hrn.1.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
          simp_rw [hpt]
          rw [lintegral_const_mul _ hm_row]
          have h1 : (∫⁻ z, ENNReal.ofReal (f_joint (r, z)) ∂μ) = 1 := by
            rw [← ENNReal.ofReal_one, ← (hrn.2.2.1 r).2.1,
              ofReal_integral_eq_lintegral_ofReal (hrn.2.2.1 r).1
                (Eventually.of_forall fun z => hrn.2.1 (r, z))]
          rw [h1, mul_one]
        simp_rw [h_row, lintegral_const]
        exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top τ univ)).ne
      refine hdom_s.mono' hm_s.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      dsimp only [K₃]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hrn.2.1 _), mul_comm (max M₂ 0) _]
        exact mul_le_mul_of_nonneg_left (hΦ_η_bd_all s p.2) (hrn.2.1 _)
      · rw [norm_zero]
        exact mul_nonneg (le_max_right _ _) (hrn.2.1 _)
    rw [integral_prod _ hint_slice]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only [K₃]
    split_ifs <;> simp
  have hF₂_int : IntervalIntegrable F₂ volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT_pos.le]
    exact hint_K₃.integral_prod_left.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hF₂_eq_int s hs).symm)
  have hF₂_eq : (∫ s in (0 : ℝ)..T, F₂ s) =
      -(∫ r in (0 : ℝ)..T, ∫ z, (g_t r : P → ℝ) z * Φ_x r z ∂μ) := by
    rw [intervalIntegral.integral_of_le hT_pos.le, integral_Ioc_eq_integral_Ioo]
    have hcongr_s : F₂ =ᵐ[τ] fun s => ∫ p : ℝ × P, K₃ (s, p) ∂(τ.prod μ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hF₂_eq_int s hs
    change (∫ s, F₂ s ∂τ) = _
    rw [integral_congr_ae hcongr_s, integral_integral_swap hint_K₃,
      integral_prod _ hint_K₃.integral_prod_right]
    have houter : (∫ r, ∫ z, ∫ s, K₃ (s, r, z) ∂τ ∂μ ∂τ) =
        -(∫ r, ∫ z, (g_t r : P → ℝ) z * Φ_x r z ∂μ ∂τ) := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hagree_Icc r (Ioo_subset_Icc_self hr)] with z hz
      have h_s_eq : (∫ s, K₃ (s, r, z) ∂τ) = ∫ s in Ioo r T, f_joint (r, z) * Φ_η s z := by
        have hset : Ioo r T = Ioi r ∩ Ioo 0 T := by
          ext s; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]; constructor
          · rintro ⟨hrs, hsT⟩; exact ⟨hrs, hr.1.trans hrs, hsT⟩
          · rintro ⟨hrs, _, hsT⟩; exact ⟨hrs, hsT⟩
        rw [hset, ← Measure.restrict_restrict measurableSet_Ioi,
          ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        dsimp only [K₃]
        simp only [Set.indicator_apply, Set.mem_Ioi]
      rw [h_s_eq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.2.le,
        intervalIntegral.integral_const_mul]
      have hftc_Φ : (∫ s in r..T, Φ_η s z) = Φ_x T z - Φ_x r z :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hasDerivAt_time_slice_langevinObservableGen U γ φ.contDiff s z)
          ((hΦ_η_joint_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (μ := volume) r T)
      have hΦ_T : Φ_x T z = 0 := by
        have h0 : (fun q : P => (φ : Z → ℝ) (T, q)) = fun _ => 0 :=
          funext fun q => hφ_end_zero T (by simp) q
        dsimp only [Φ_x, langevinObservableGen, langevinTransportOp, langevinOUOp, phaseVelLaplacian]
        rw [h0]
        simp
      rw [hftc_Φ, hΦ_T, zero_sub, mul_neg, ← hz]
    rw [houter]
    dsimp only [τ]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT_pos.le]
  have hmain_split : (∫ s in (0 : ℝ)..T, ∫ z, (g_t s : P → ℝ) z * η s z ∂μ) =
      (∫ s in (0 : ℝ)..T, F₁ s) + ∫ s in (0 : ℝ)..T, F₂ s := by
    rw [← intervalIntegral.integral_add hF₁_int hF₂_int]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT_pos.le] at hs
    exact hpde_slice s hs
  rw [hmain_split, hF₁_zero, hF₂_eq, zero_add, neg_add_cancel]

end SpaceTimeWeakPDE

section Proposition4_8

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Phase" => WithLp 2 (V × V)
local notation "Z" => ℝ × P

/-- Proposition 4.8 (finite-horizon controlled current and exact entropy balance):
for any initial probability density `f ∈ L¹(μ)` with finite second moment and finite relative
entropy, the Langevin density curve `ν_t = (P_t^* f) μ` is `W₂`-continuous with finite second
moments on `[0, T]`, has finite time-integrated velocity Fisher information and controlled weak
current `W = -(γ * 2 √f) • H` with action `γ² ∫₀ᵀ I_v(g_t) dt < ∞`, and satisfies the exact
real and extended-nonnegative entropy balance on every subinterval `[s, t] ⊆ [0, T]`. -/
theorem langevinDensitySemigroupL1_controlled_current_and_entropy_balance
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (hμ2 : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) < ⊤)
    {γ : ℝ} (hγ : 0 < γ) {T : ℝ} (hT : 0 ≤ T)
    (f : Lp ℝ 1 ((gibbsMeasure volume U hZ).prod (stdGaussian V)))
    (hf0 : 0 ≤ᵐ[(gibbsMeasure volume U hZ).prod (stdGaussian V)] (f : P → ℝ))
    (hf1 : (∫ z, (f : P → ℝ) z ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) = 1)
    (hinitial2 : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂(((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
        (fun z => ENNReal.ofReal ((f : P → ℝ) z)))) < ⊤)
    (hinitialEntropy : klDiv (((gibbsMeasure volume U hZ).prod (stdGaussian V)).withDensity
        (fun z => ENNReal.ofReal ((f : P → ℝ) z)))
      ((gibbsMeasure volume U hZ).prod (stdGaussian V)) < ⊤) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    let ν := langevinProbabilityCurve U hU hZ hK γ hγ.le hT f hf0 hf1
    let ν_lp : Icc 0 T → ProbabilityMeasure Phase := fun t => (ν t).map (WithLp.toLp 2)
    let g : Icc (0 : ℝ) T → P → ℝ := fun s z =>
      (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le s.1 f : P → ℝ) z
    let κ := probabilityCurveKernel hT ν
    let f_joint : Z → ℝ := fun p => (κ.rnDeriv (Kernel.const ℝ μ) p.1 p.2).toReal
    let w : P → ℝ := fun z =>
      (Real.exp (-U z.1) / (∫ x, Real.exp (-U x))) * stdGaussianPDFReal z.2
    let ρ : Z → ℝ := fun p => w p.2 * f_joint p
    let Ω : Opens Z := ⟨Ioo 0 T ×ˢ (univ : Set P), isOpen_Ioo.prod isOpen_univ⟩
    let J_curr : (Z → V) → Z → Z := fun W p =>
      (ρ p, (ρ p • p.2.2, -ρ p • gradient U p.2.1 + w p.2 • W p))
    (∀ t : Icc 0 T, (∫⁻ z : Phase, ‖z‖ₑ ^ (2 : ℝ) ∂(ν_lp t : Measure Phase)) < ⊤) ∧
    (∀ t : Icc 0 T, Tendsto (fun s => wasserstein 2 (ν_lp s) (ν_lp t)) (𝓝 t) (𝓝 0)) ∧
    (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
      (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT t).1 hf0)
      ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT t).1 f).trans hf1)
      ∂volume.restrict (Ioo 0 T)) < ⊤ ∧
    (∃ H : Z → V, StronglyMeasurable H ∧
      MemLp H 2 ((volume.restrict (Ioo 0 T)).prod μ) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
          (fun z => Real.sqrt (f_joint (t, z))) (fun z => H (t, z))) ∧
      let W : Z → V := fun p => -((γ * (2 * Real.sqrt (f_joint p))) • H p)
      Measurable W ∧
      (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (g (projIcc 0 T hT t) z)
        ∂μ ∂volume.restrict (Ioo 0 T)) =
        ENNReal.ofReal (γ ^ 2) * ∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT t).1 hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT t).1 f).trans hf1)
          ∂volume.restrict (Ioo 0 T) ∧
      (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (g (projIcc 0 T hT t) z)
        ∂μ ∂volume.restrict (Ioo 0 T)) < ⊤ ∧
      LocallyIntegrableOn (J_curr W) Ω volume ∧
      (∀ φ : 𝓓(Ω, ℝ), (∫ p in Ω, fderiv ℝ φ p (J_curr W p)) = 0)) ∧
    (∀ t ∈ Icc 0 T, klDiv (ν (projIcc 0 T hT t) : Measure P) μ < ⊤) ∧
    AbsolutelyContinuousOnInterval
      (fun t => (klDiv (ν (projIcc 0 T hT t) : Measure P) μ).toReal) 0 T ∧
    IntervalIntegrable
      (fun r => (velocityFisherInformation U hZ (g (projIcc 0 T hT r))
        (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 hf0)
        ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 f).trans hf1)).toReal)
      volume 0 T ∧
    (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      (klDiv (ν (projIcc 0 T hT t) : Measure P) μ).toReal +
        γ * (∫ r in s..t, (velocityFisherInformation U hZ (g (projIcc 0 T hT r))
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 f).trans hf1)).toReal) =
        (klDiv (ν (projIcc 0 T hT s) : Measure P) μ).toReal) ∧
    (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      klDiv (ν (projIcc 0 T hT t) : Measure P) μ +
        ENNReal.ofReal γ * ∫⁻ r, velocityFisherInformation U hZ (g (projIcc 0 T hT r))
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 f).trans hf1)
          ∂volume.restrict (Ioo s t) =
        klDiv (ν (projIcc 0 T hT s) : Measure P) μ) := by
  intro μ ν ν_lp g κ f_joint w ρ Ω J_curr
  let τ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hg0 : ∀ s : Icc (0 : ℝ) T, ∀ᵐ z ∂μ, 0 ≤ g s z := fun s =>
    langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le s.1 hf0
  have hmass : ∀ s : Icc (0 : ℝ) T, (∫ z, g s z ∂μ) = 1 := fun s => by
    dsimp only [g]
    rw [integral_langevinDensitySemigroupL1, hf1]
  have hν : ∀ s : Icc (0 : ℝ) T,
      (ν s : Measure P) = μ.withDensity (fun z => ENNReal.ofReal (g s z)) := fun s =>
    langevinProbabilityCurve_apply_coe U hU hZ hK γ hγ.le hT f hf0 hf1 s
  have hν0_eq : (ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P) =
      μ.withDensity (fun z => ENNReal.ofReal ((f : P → ℝ) z)) := by
    rw [hν ⟨0, ⟨le_rfl, hT⟩⟩]
    congr 1
    funext z
    dsimp only [g]
    rw [langevinDensitySemigroupL1_zero U hU hZ hK γ hγ.le, one_apply_eq_self]
  have hinitial2_ν : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂(ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P)) < ⊤ := by
    simpa only [hν0_eq] using hinitial2
  have hinitialEntropy_ν : klDiv (ν ⟨0, ⟨le_rfl, hT⟩⟩ : Measure P) μ < ⊤ := by
    simpa only [hν0_eq] using hinitialEntropy
  have hFisher_raw := langevinDensitySemigroupL1_fisher_le_klDiv U hU hZ hK hγ hT f hf0 hf1
  have hFisher_lt_raw :
      (∫⁻ t, velocityFisherInformation U hZ
        (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : P → ℝ)
        (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le t hf0)
        ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f).trans hf1)
        ∂τ) < ⊤ := by
    have hmul_lt : ENNReal.ofReal γ * ∫⁻ t, velocityFisherInformation U hZ
        (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : P → ℝ)
        (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le t hf0)
        ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f).trans hf1)
        ∂τ < ⊤ :=
      lt_of_le_of_lt (le_add_self.trans hFisher_raw) hinitialEntropy
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hγ).ne'] at hmul_lt
    exact lt_irrefl ⊤ hmul_lt
  have hFisher_eq_raw :
      (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
        (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT t).1 hf0)
        ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT t).1 f).trans hf1)
        ∂τ) =
      ∫⁻ t, velocityFisherInformation U hZ
        (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : P → ℝ)
        (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le t hf0)
        ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f).trans hf1) ∂τ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hproj : (projIcc 0 T hT t : ℝ) = t := by
      rw [projIcc_of_mem hT (Ioo_subset_Icc_self ht)]
    exact velocityFisherInformation_congr_ae U hZ _ _ _ hU _ _
      (Eventually.of_forall fun z => by dsimp only [g]; rw [hproj])
  have hFisher : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
      (hg0 (projIcc 0 T hT t)) (hmass (projIcc 0 T hT t)) ∂τ) < ⊤ := by
    have hcongr : (∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
        (hg0 (projIcc 0 T hT t)) (hmass (projIcc 0 T hT t)) ∂τ) =
        ∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT t).1 hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT t).1 f).trans hf1)
          ∂τ := lintegral_congr fun t => velocityFisherInformation_congr_ae U hZ _ _ _ hU _ _ Filter.EventuallyEq.rfl
    rw [hcongr, hFisher_eq_raw]
    exact hFisher_lt_raw
  obtain ⟨H, hH_sm, hH_mem, hH_wg, hH_en, hW_ctrl_meas, hW_ctrl_act, hW_ctrl_loc, _, h_equiv⟩ :=
    weak_langevin_pde_iff_controlled_current hT U hU hZ γ ν g hg0 hmass hν hFisher
      (fun _ => (0 : V)) measurable_const (by simp)
  let W_ctrl : Z → V := fun p => f_joint p • (0 : V) - (γ * (2 * Real.sqrt (f_joint p))) • H p
  let W : Z → V := fun p => -((γ * (2 * Real.sqrt (f_joint p))) • H p)
  have hW_eq : W_ctrl = W := by
    funext p
    dsimp only [W_ctrl, W]
    rw [smul_zero, zero_sub]
  have hW_meas : Measurable W := by
    rw [← hW_eq]; exact hW_ctrl_meas
  have hW_act_lt : (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ ∂τ) < ⊤ := by
    simpa only [← hW_eq] using hW_ctrl_act
  have hW_loc : LocallyIntegrableOn (J_curr W) Ω volume := by
    simpa only [← hW_eq] using hW_ctrl_loc
  have hW_weak : ∀ φ : 𝓓(Ω, ℝ), (∫ p in Ω, fderiv ℝ φ p (J_curr W p)) = 0 := by
    rw [← hW_eq]
    exact h_equiv.mp (langevinDensitySemigroupL1_spacetime_weak_pde U hU hZ hK γ hγ.le hT f hf0 hf1)
  have hrn := narrow_curve_joint_density hT ν μ g hg0 hmass hν
  change Measurable f_joint ∧ (∀ p, 0 ≤ f_joint p) ∧
    (∀ t, Integrable (fun z => f_joint (t, z)) μ ∧ (∫ z, f_joint (t, z) ∂μ) = 1 ∧
      μ.withDensity (fun z => ENNReal.ofReal (f_joint (t, z))) = κ t) ∧
    ∀ s : Icc 0 T, (fun z => f_joint (s.1, z)) =ᵐ[μ] g s at hrn
  have hagree (t : ℝ) : (fun z => f_joint (t, z)) =ᵐ[μ] g (projIcc 0 T hT t) :=
    kernel_density_ae_eq_of_withDensity κ μ t
      (integrable_of_integral_eq_one (hmass (projIcc 0 T hT t))).aemeasurable
      (hg0 (projIcc 0 T hT t)) (hν (projIcc 0 T hT t))
  have hμac : μ ≪ volume := gibbs_prod_ac_volume U hZ
  have hback : volume ≪ μ := volume_ac_gibbs_prod U hU hZ
  have hW_act_eq :
      (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ ∂τ) =
        ENNReal.ofReal (γ ^ 2) * ∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT t).1 hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT t).1 f).trans hf1)
          ∂τ := by
    have h_inner : ∀ᵐ t ∂τ,
        (∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ) =
          ENNReal.ofReal (γ ^ 2) * ((4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ) := by
      filter_upwards [hH_wg] with t ht_wg
      have hH_zero : ∀ᵐ z ∂μ, f_joint (t, z) = 0 → H (t, z) = 0 := by
        filter_upwards [hμac.ae_le (HasWeakGradientAlong.ae_eq_zero_on_zero ht_wg)] with z hz hfz0
        exact hz (by change Real.sqrt (f_joint (t, z)) = 0; rw [hfz0, Real.sqrt_zero])
      rw [← lintegral_const_mul' (4 : ℝ≥0∞) _ (by simp),
        ← lintegral_const_mul' (ENNReal.ofReal (γ ^ 2)) _ (by simp)]
      refine lintegral_congr_ae ?_
      filter_upwards [hagree t, hH_zero] with z hz_fg hz_zero
      rw [← hz_fg]
      rcases eq_or_lt_of_le (hrn.2.1 (t, z)) with h0 | hpos
      · have hh0 : H (t, z) = 0 := hz_zero h0.symm
        simp [W, ← h0, hh0]
      · have hnorm_sq : ‖W (t, z)‖ ^ 2 = (γ ^ 2 * 4 * ‖H (t, z)‖ ^ 2) * f_joint (t, z) := by
          dsimp only [W]
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
            mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sq_sqrt (hrn.2.1 (t, z))]
          ring
        have hcoe_sq : (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖W (t, z)‖ ^ 2) := by
          change (‖W (t, z)‖ₑ : ℝ≥0∞) ^ 2 = _
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        rw [hcoe_sq, hnorm_sq,
          ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity),
          show ENNReal.ofReal (4 : ℝ) = (4 : ℝ≥0∞) by norm_num,
          ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
        ring
    have hmH : Measurable fun p : Z => ENNReal.ofReal (‖H p‖ ^ 2) :=
      (hH_sm.measurable.norm.pow_const 2).ennreal_ofReal
    have hm_t : (∫⁻ t, (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ ∂τ) =
        (4 : ℝ≥0∞) * ∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2) ∂τ.prod μ := by
      calc
        (∫⁻ t, (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ ∂τ)
            = ∫⁻ t, ∫⁻ z, (4 : ℝ≥0∞) * ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ ∂τ :=
              lintegral_congr fun t => (lintegral_const_mul' (4 : ℝ≥0∞) _ (by simp)).symm
        _ = ∫⁻ p, (4 : ℝ≥0∞) * ENNReal.ofReal (‖H p‖ ^ 2) ∂τ.prod μ :=
              (lintegral_prod _ (measurable_const.mul hmH).aemeasurable).symm
        _ = (4 : ℝ≥0∞) * ∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2) ∂τ.prod μ :=
              lintegral_const_mul' (4 : ℝ≥0∞) _ (by simp)
    calc
      (∫⁻ t, ∫⁻ z, (‖W (t, z)‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (g (projIcc 0 T hT t) z) ∂μ ∂τ)
          = ∫⁻ t, ENNReal.ofReal (γ ^ 2) *
              ((4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ) ∂τ :=
            lintegral_congr_ae h_inner
      _ = ENNReal.ofReal (γ ^ 2) * ∫⁻ t, (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (t, z)‖ ^ 2) ∂μ ∂τ :=
            lintegral_const_mul' _ _ (by simp)
      _ = ENNReal.ofReal (γ ^ 2) * ((4 : ℝ≥0∞) * ∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2) ∂τ.prod μ) := by
            rw [hm_t]
      _ = ENNReal.ofReal (γ ^ 2) * ∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
            (hg0 (projIcc 0 T hT t)) (hmass (projIcc 0 T hT t)) ∂τ := by rw [hH_en]
      _ = ENNReal.ofReal (γ ^ 2) * ∫⁻ t, velocityFisherInformation U hZ (g (projIcc 0 T hT t))
            (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT t).1 hf0)
            ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT t).1 f).trans hf1)
            ∂τ := by
            congr 1
  obtain ⟨c, C₀, hc, _, hE_base⟩ :=
    exists_coercive_quadratic_correction_of_hessian_lower_bound (hU.of_le (by norm_num)) hK
  have hE : ∀ z : P, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 := fun z => by
    have h1 := hE_base z.1; linarith
  have hsup := SpaceTimeHWI.Paper.superposition_controlled_paths T hT U hU hZ K hK c C₀ hc hE
    hμ2 ν g hg0 hmass hν hinitial2_ν hinitialEntropy_ν W hW_meas hW_act_lt ⟨hW_loc, hW_weak⟩
  have hchain := SpaceTimeHWI.Paper.entropy_chain_rule T hT U hU hZ K hK
    hμ2 ν g hg0 hmass hν hinitial2_ν hinitialEntropy_ν W hW_meas hW_act_lt hFisher ⟨hW_loc, hW_weak⟩
  obtain ⟨G, hG_sm, hG_wg, hchain_fib, hchain_abs, hchain_ii, hchain_lt, hchain_AC, hchain_eq⟩ :=
    hchain
  have hH_en_lt : (∫⁻ r, (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (r, z)‖ ^ 2) ∂μ ∂τ) < ⊤ := by
    have hm0 : Measurable fun p : Z => ENNReal.ofReal (‖H p‖ ^ 2) :=
      (hH_sm.measurable.norm.pow_const 2).ennreal_ofReal
    have heq : (∫⁻ r, (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (r, z)‖ ^ 2) ∂μ ∂τ) =
        (4 : ℝ≥0∞) * ∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2) ∂τ.prod μ := by
      calc
        (∫⁻ r, (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (r, z)‖ ^ 2) ∂μ ∂τ)
            = ∫⁻ r, ∫⁻ z, (4 : ℝ≥0∞) * ENNReal.ofReal (‖H (r, z)‖ ^ 2) ∂μ ∂τ :=
              lintegral_congr fun r => (lintegral_const_mul' (4 : ℝ≥0∞) _ (by simp)).symm
        _ = ∫⁻ p, (4 : ℝ≥0∞) * ENNReal.ofReal (‖H p‖ ^ 2) ∂τ.prod μ :=
              (lintegral_prod _ (measurable_const.mul hm0).aemeasurable).symm
        _ = (4 : ℝ≥0∞) * ∫⁻ p, ENNReal.ofReal (‖H p‖ ^ 2) ∂τ.prod μ :=
              lintegral_const_mul' (4 : ℝ≥0∞) _ (by simp)
    rw [heq, hH_en]
    exact hFisher
  have hH_aem : AEMeasurable
      (fun r : ℝ => (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (r, z)‖ ^ 2) ∂μ) τ :=
    (measurable_const.mul
      ((hH_sm.measurable.norm.pow_const 2).ennreal_ofReal.lintegral_prod_right')).aemeasurable
  have hH_lt_ae := ae_lt_top' hH_aem hH_en_lt.ne
  have hw0 : ∀ z, 0 < w z := gibbs_phase_density_pos U hZ
  have hrate_ae : ∀ᵐ r ∂τ,
      (∫ z, inner ℝ (W (r, z)) (G (r, z)) / g (projIcc 0 T hT r) z ∂μ) =
        -γ * (velocityFisherInformation U hZ (g (projIcc 0 T hT r))
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 f).trans hf1)).toReal ∧
      velocityFisherInformation U hZ (g (projIcc 0 T hT r))
        (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 hf0)
        ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 f).trans hf1) < ⊤ := by
    filter_upwards [hH_wg, hH_lt_ae, hG_wg, hchain_fib] with r hr_wg hr_lt hr_G hr_chain
    have hf_r_meas : Measurable (fun z => f_joint (r, z)) := hrn.1.comp measurable_prodMk_left
    have hf_r_nn : ∀ z, 0 ≤ f_joint (r, z) := fun z => hrn.2.1 (r, z)
    have hf_r_mass : (∫ z, f_joint (r, z) ∂μ) = 1 := (hrn.2.2.1 r).2.1
    have hws := gibbs_weak_score_and_action U hU hZ hr_wg (Eventually.of_forall hf_r_nn) hf_r_mass hr_lt.ne
    have hratio := gibbs_density_ratio_weak_velocity_gradient U hU hZ hws.1
    have hwg_f : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
        (fun z => f_joint (r, z)) (fun z => (2 * Real.sqrt (f_joint (r, z))) • H (r, z)) := by
      refine hratio.congr_ae (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
      · dsimp only
        rw [mul_div_cancel_left₀ _ (hw0 z).ne']
      · dsimp only
        rw [smul_smul, show (w z)⁻¹ * (2 * w z * Real.sqrt (f_joint (r, z))) =
            2 * Real.sqrt (f_joint (r, z)) by field_simp [(hw0 z).ne']]
    have hwg_g_from_H : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
        (g (projIcc 0 T hT r)) (fun z => (2 * Real.sqrt (f_joint (r, z))) • H (r, z)) := by
      refine hwg_f.congr_ae ?_ Filter.EventuallyEq.rfl
      rw [Opens.coe_top, Measure.restrict_univ]
      exact hback.ae_le (hagree r)
    have hG_eq_H : (fun z => G (r, z)) =ᵐ[μ] fun z => (2 * Real.sqrt (f_joint (r, z))) • H (r, z) := by
      have hwg_g_from_G : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
          (g (projIcc 0 T hT r)) (fun z => G (r, z)) := hr_G
      have huniq := hwg_g_from_G.unique hwg_g_from_H
      rw [Opens.coe_top, Measure.restrict_univ] at huniq
      exact hμac.ae_le huniq
    have hH_zero : ∀ᵐ z ∂μ, f_joint (r, z) = 0 → H (r, z) = 0 := by
      filter_upwards [hμac.ae_le (HasWeakGradientAlong.ae_eq_zero_on_zero hr_wg)] with z hz hfz0
      exact hz (by change Real.sqrt (f_joint (r, z)) = 0; rw [hfz0, Real.sqrt_zero])
    have hH_r_sq_lt : (∫⁻ z, ENNReal.ofReal (‖H (r, z)‖ ^ 2) ∂μ) < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have : (4 : ℝ≥0∞) * (⊤ : ℝ≥0∞) = ⊤ := ENNReal.mul_top (by norm_num)
      exact hr_lt.ne (by rw [htop, this])
    have hH_r_sq_int : Integrable (fun z => ‖H (r, z)‖ ^ 2) μ :=
      (lintegral_ofReal_ne_top_iff_integrable
        ((hH_sm.measurable.comp measurable_prodMk_left).norm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun _ => sq_nonneg _)).mp hH_r_sq_lt.ne
    have hpt_eq : (fun z => inner ℝ (W (r, z)) (G (r, z)) / g (projIcc 0 T hT r) z) =ᵐ[μ]
        fun z => -(4 * γ) * ‖H (r, z)‖ ^ 2 := by
      filter_upwards [hagree r, hG_eq_H, hH_zero] with z hz_gf hz_GH hz_zero
      rw [← hz_gf, hz_GH]
      rcases eq_or_lt_of_le (hf_r_nn z) with h0 | hpos
      · have hh0 : H (r, z) = 0 := hz_zero h0.symm
        simp [W, ← h0, hh0]
      · have hnum : inner ℝ (W (r, z)) ((2 * Real.sqrt (f_joint (r, z))) • H (r, z)) =
            f_joint (r, z) * (-(4 * γ) * ‖H (r, z)‖ ^ 2) := by
          dsimp only [W]
          rw [inner_neg_left, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
          have hsqf : Real.sqrt (f_joint (r, z)) * Real.sqrt (f_joint (r, z)) = f_joint (r, z) :=
            Real.mul_self_sqrt (hf_r_nn z)
          calc
            -(γ * (2 * Real.sqrt (f_joint (r, z))) * (2 * Real.sqrt (f_joint (r, z)) * ‖H (r, z)‖ ^ 2))
                = -(4 * γ) * (Real.sqrt (f_joint (r, z)) * Real.sqrt (f_joint (r, z))) * ‖H (r, z)‖ ^ 2 := by
                  ring
            _ = f_joint (r, z) * (-(4 * γ) * ‖H (r, z)‖ ^ 2) := by rw [hsqf]; ring
        rw [hnum, mul_div_cancel_left₀ _ hpos.ne']
    have hfisher_r_eq : velocityFisherInformation U hZ (g (projIcc 0 T hT r))
        (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 hf0)
        ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 f).trans hf1) =
        (4 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (‖H (r, z)‖ ^ 2) ∂μ := by
      have hcongr := velocityFisherInformation_congr_ae U hZ (g (projIcc 0 T hT r))
        (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 hf0)
        ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 f).trans hf1) hU
        (Eventually.of_forall hf_r_nn) hf_r_mass (hagree r).symm
      rw [hcongr]
      exact velocityFisherInformation_eq_lintegral U hZ _ (Eventually.of_forall hf_r_nn) hf_r_mass hr_wg
    have hfisher_toReal :
        (velocityFisherInformation U hZ (g (projIcc 0 T hT r))
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 f).trans hf1)).toReal =
          4 * ∫ z, ‖H (r, z)‖ ^ 2 ∂μ := by
      rw [hfisher_r_eq, ENNReal.toReal_mul, show (4 : ℝ≥0∞).toReal = 4 by norm_num]
      congr 1
      exact (integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall (fun z => sq_nonneg (‖H (r, z)‖)))
        ((hH_sm.measurable.comp measurable_prodMk_left).norm.pow_const 2).aestronglyMeasurable).symm
    refine ⟨?_, by rw [hfisher_r_eq]; exact hr_lt⟩
    rw [integral_congr_ae hpt_eq, integral_const_mul, hfisher_toReal]
    ring
  have hFisher_ii : IntervalIntegrable
      (fun r => (velocityFisherInformation U hZ (g (projIcc 0 T hT r))
        (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 hf0)
        ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 f).trans hf1)).toReal)
      volume 0 T := by
    have h_ii_mul := hchain_ii.const_mul (-γ⁻¹)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT] at h_ii_mul ⊢
    refine h_ii_mul.congr ?_
    filter_upwards [hrate_ae] with r hr
    change -γ⁻¹ * (∫ z, inner ℝ (W (r, z)) (G (r, z)) / g (projIcc 0 T hT r) z ∂μ) =
      (velocityFisherInformation U hZ (g (projIcc 0 T hT r))
        (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 hf0)
        ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 f).trans hf1)).toReal
    rw [hr.1]
    field_simp [hγ.ne']
  have h_real_bal : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      (klDiv (ν (projIcc 0 T hT t) : Measure P) μ).toReal +
        γ * (∫ r in s..t, (velocityFisherInformation U hZ (g (projIcc 0 T hT r))
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 f).trans hf1)).toReal) =
        (klDiv (ν (projIcc 0 T hT s) : Measure P) μ).toReal := by
    intro s hs t ht hst
    have hce := hchain_eq s hs t ht hst
    have hrate_Ioo := (ae_restrict_iff' measurableSet_Ioo).mp hrate_ae
    have h_int_ae : ∀ᵐ r ∂volume, r ∈ uIoc s t →
        inner ℝ (W (r, 0)) (G (r, 0)) = inner ℝ (W (r, 0)) (G (r, 0)) := Eventually.of_forall fun _ _ => rfl
    have hae_neT : ∀ᵐ r : ℝ ∂volume, r ≠ T := ae_iff.mpr (by simp)
    have h_sub_ae : ∀ᵐ r ∂volume, r ∈ uIoc s t →
        (∫ z, inner ℝ (W (r, z)) (G (r, z)) / g (projIcc 0 T hT r) z ∂μ) =
          -γ * (velocityFisherInformation U hZ (g (projIcc 0 T hT r))
            (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 hf0)
            ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 f).trans hf1)).toReal := by
      rw [uIoc_of_le hst]
      filter_upwards [hrate_Ioo, hae_neT] with r hr_ioo hrT hr_ioc
      have hr_in : r ∈ Ioo 0 T :=
        ⟨lt_of_le_of_lt hs.1 hr_ioc.1, lt_of_le_of_ne (hr_ioc.2.trans ht.2) hrT⟩
      exact (hr_ioo hr_in).1
    have h_int_eq :
        (∫ u in s..t, ∫ z, inner ℝ (W (u, z)) (G (u, z)) / g (projIcc 0 T hT u) z ∂μ) =
          -γ * ∫ r in s..t, (velocityFisherInformation U hZ (g (projIcc 0 T hT r))
            (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 hf0)
            ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 f).trans hf1)).toReal := by
      rw [intervalIntegral.integral_congr_ae h_sub_ae, intervalIntegral.integral_const_mul]
    have hce' : (klDiv (ν (projIcc 0 T hT t) : Measure P) μ).toReal -
        (klDiv (ν (projIcc 0 T hT s) : Measure P) μ).toReal =
        ∫ u in s..t, ∫ z, inner ℝ (W (u, z)) (G (u, z)) / g (projIcc 0 T hT u) z ∂μ := hce
    rw [h_int_eq] at hce'
    linarith
  have h_enn_bal : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      klDiv (ν (projIcc 0 T hT t) : Measure P) μ +
        ENNReal.ofReal γ * ∫⁻ r, velocityFisherInformation U hZ (g (projIcc 0 T hT r))
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 f).trans hf1)
          ∂volume.restrict (Ioo s t) =
        klDiv (ν (projIcc 0 T hT s) : Measure P) μ := by
    intro s hs t ht hst
    have h_sub_meas : volume.restrict (Ioo s t) ≤ τ :=
      Measure.restrict_mono (Set.Ioo_subset_Ioo hs.1 ht.2) le_rfl
    have h_lt_sub : ∀ᵐ r ∂volume.restrict (Ioo s t),
        velocityFisherInformation U hZ (g (projIcc 0 T hT r))
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 f).trans hf1) < ⊤ :=
      ae_mono h_sub_meas (hrate_ae.mono fun _ hr => hr.2)
    have h_int_sub : IntegrableOn
        (fun r => (velocityFisherInformation U hZ (g (projIcc 0 T hT r))
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 f).trans hf1)).toReal)
        (Ioo s t) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mp
        (hFisher_ii.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hT]) (by rwa [uIcc_of_le hT]))))
    have h_ofReal_lint :
        ENNReal.ofReal (∫ r in s..t, (velocityFisherInformation U hZ (g (projIcc 0 T hT r))
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 f).trans hf1)).toReal) =
          ∫⁻ r, velocityFisherInformation U hZ (g (projIcc 0 T hT r))
            (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 hf0)
            ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 f).trans hf1)
            ∂volume.restrict (Ioo s t) := by
      rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal h_int_sub (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
      refine lintegral_congr_ae ?_
      filter_upwards [h_lt_sub] with r hr
      exact ENNReal.ofReal_toReal hr.ne
    have h_of := congrArg ENNReal.ofReal (h_real_bal s hs t ht hst)
    have h_int_nn : 0 ≤ ∫ r in s..t, (velocityFisherInformation U hZ (g (projIcc 0 T hT r))
        (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 hf0)
        ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 T hT r).1 f).trans hf1)).toReal := by
      rw [intervalIntegral.integral_of_le hst]
      exact integral_nonneg fun _ => ENNReal.toReal_nonneg
    have hlt_t : klDiv (ν (projIcc 0 T hT t) : Measure P) μ ≠ ⊤ := (hchain_lt t ht).ne
    have hlt_s : klDiv (ν (projIcc 0 T hT s) : Measure P) μ ≠ ⊤ := (hchain_lt s hs).ne
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hγ.le h_int_nn),
      ENNReal.ofReal_mul hγ.le, h_ofReal_lint,
      ENNReal.ofReal_toReal hlt_t, ENNReal.ofReal_toReal hlt_s] at h_of
    exact h_of
  exact ⟨hsup.1, hsup.2.1,
    by simpa only [← hFisher_eq_raw] using hFisher_lt_raw,
    ⟨H, hH_sm, hH_mem, hH_wg, hW_meas, hW_act_eq, hW_act_lt, hW_loc, hW_weak⟩,
    fun t ht => (hchain_lt t ht).lt_top,
    hchain_AC, hFisher_ii, h_real_bal, h_enn_bal⟩

/-- **Proposition 4.8 (`prop:semigroup-paths`) of Li--Lu (`arXiv:2611.04831v2`)**:
global Langevin semigroup property, positivity and mass conservation (nonexplosion), invariance of
`μ`, closed-time `W₂`-continuity and finite second moments on `[0, T]` for every finite-moment
finite-entropy initial density, and exact real and extended-nonnegative entropy balance along the
evolution. -/
theorem langevin_semigroup_paths_and_entropy_balance
    (U : V → ℝ) (hU : ContDiff ℝ ∞ U) (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (hμ2 : (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ∂((gibbsMeasure volume U hZ).prod (stdGaussian V))) < ⊤)
    {γ : ℝ} (hγ : 0 < γ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian V)
    langevinDensitySemigroupL1 U hU hZ hK γ hγ.le 0 = 1 ∧
    (∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t →
      langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (s + t) =
        (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le s).comp
          (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t)) ∧
    (∀ t : ℝ, langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t
        ((memLp_const (1 : ℝ)).toLp (fun _ : P => (1 : ℝ))) =
        (memLp_const (1 : ℝ)).toLp (fun _ : P => (1 : ℝ))) ∧
    (∀ (t : ℝ) (f : Lp ℝ 1 μ),
      (0 ≤ᵐ[μ] (f : P → ℝ) →
        0 ≤ᵐ[μ] (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : P → ℝ)) ∧
      (∫ z, (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : P → ℝ) z ∂μ) =
        ∫ z, (f : P → ℝ) z ∂μ) ∧
    (∀ (f : Lp ℝ 1 μ) (hf0 : 0 ≤ᵐ[μ] (f : P → ℝ)) (hf1 : (∫ z, (f : P → ℝ) z ∂μ) = 1),
      (∫⁻ z : P, ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
        ∂(μ.withDensity fun z => ENNReal.ofReal ((f : P → ℝ) z))) < ⊤ →
      klDiv (μ.withDensity fun z => ENNReal.ofReal ((f : P → ℝ) z)) μ < ⊤ →
      (∀ (T : ℝ) (hT : 0 ≤ T),
        let ν := langevinProbabilityCurve U hU hZ hK γ hγ.le hT f hf0 hf1
        let ν_lp : Icc 0 T → ProbabilityMeasure Phase := fun s => (ν s).map (WithLp.toLp 2)
        (∀ s : Icc 0 T, (ν s : Measure P) = μ.withDensity (fun z =>
          ENNReal.ofReal ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le s.1 f : P → ℝ) z))) ∧
        (∀ s : Icc 0 T, (∫⁻ z : Phase, ‖z‖ₑ ^ (2 : ℝ) ∂(ν_lp s : Measure Phase)) < ⊤) ∧
        (∀ s : Icc 0 T, Tendsto (fun r => wasserstein 2 (ν_lp r) (ν_lp s)) (𝓝 s) (𝓝 0))) ∧
      (∀ (t : ℝ) (_ht : 0 ≤ t),
        klDiv (μ.withDensity fun z =>
            ENNReal.ofReal ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : P → ℝ) z)) μ < ⊤ ∧
        IntervalIntegrable (fun r => (velocityFisherInformation U hZ
            (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le r f : P → ℝ)
            (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le r hf0)
            ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le r f).trans hf1)).toReal)
          volume 0 t ∧
        klDiv (μ.withDensity fun z =>
            ENNReal.ofReal ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : P → ℝ) z)) μ +
          ENNReal.ofReal γ * ∫⁻ r, velocityFisherInformation U hZ
            (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le r f : P → ℝ)
            (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le r hf0)
            ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le r f).trans hf1)
            ∂volume.restrict (Ioo 0 t) =
          klDiv (μ.withDensity fun z => ENNReal.ofReal ((f : P → ℝ) z)) μ ∧
        (klDiv (μ.withDensity fun z =>
            ENNReal.ofReal ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : P → ℝ) z)) μ).toReal +
          γ * ∫ r in (0 : ℝ)..t, (velocityFisherInformation U hZ
            (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le r f : P → ℝ)
            (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le r hf0)
            ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le r f).trans hf1)).toReal =
          (klDiv (μ.withDensity fun z => ENNReal.ofReal ((f : P → ℝ) z)) μ).toReal)) := by
  intro μ
  refine ⟨langevinDensitySemigroupL1_zero U hU hZ hK γ hγ.le,
    fun hs ht => langevinDensitySemigroupL1_add U hU hZ hK γ hγ.le hs ht,
    langevinDensitySemigroupL1_one U hU hZ hK γ hγ.le,
    fun t f => ⟨fun hf => langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le t hf,
      integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f⟩,
    fun f hf0 hf1 hinit2 hinitEnt => ⟨?_, ?_⟩⟩
  · intro T hT
    have hmain := langevinDensitySemigroupL1_controlled_current_and_entropy_balance
      U hU hZ hK hμ2 hγ hT f hf0 hf1 hinit2 hinitEnt
    exact ⟨fun s => langevinProbabilityCurve_apply_coe U hU hZ hK γ hγ.le hT f hf0 hf1 s,
      hmain.1, hmain.2.1⟩
  · intro t ht
    have hmain := langevinDensitySemigroupL1_controlled_current_and_entropy_balance
      U hU hZ hK hμ2 hγ ht f hf0 hf1 hinit2 hinitEnt
    obtain ⟨_, _, _, _, hkl_lt, _, h_ii, h_real_bal, h_enn_bal⟩ := hmain
    have hν0 : (langevinProbabilityCurve U hU hZ hK γ hγ.le ht f hf0 hf1
        ⟨0, ⟨le_rfl, ht⟩⟩ : Measure P) =
        μ.withDensity (fun z => ENNReal.ofReal ((f : P → ℝ) z)) := by
      rw [langevinProbabilityCurve_apply_coe]
      congr 1; funext z
      rw [langevinDensitySemigroupL1_zero U hU hZ hK γ hγ.le, one_apply_eq_self]
    have hνt : (langevinProbabilityCurve U hU hZ hK γ hγ.le ht f hf0 hf1
        ⟨t, ⟨ht, le_rfl⟩⟩ : Measure P) =
        μ.withDensity (fun z =>
          ENNReal.ofReal ((langevinDensitySemigroupL1 U hU hZ hK γ hγ.le t f : P → ℝ) z)) :=
      langevinProbabilityCurve_apply_coe U hU hZ hK γ hγ.le ht f hf0 hf1 ⟨t, ⟨ht, le_rfl⟩⟩
    have hproj0 : projIcc 0 t ht 0 = ⟨0, ⟨le_rfl, ht⟩⟩ :=
      projIcc_of_mem ht (left_mem_Icc.mpr ht)
    have hprojt : projIcc 0 t ht t = ⟨t, ⟨ht, le_rfl⟩⟩ :=
      projIcc_of_mem ht (right_mem_Icc.mpr ht)
    have h_ae_eq : ∀ᵐ r ∂volume, r ∈ uIoc 0 t →
        (velocityFisherInformation U hZ
          (fun z => (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 t ht r).1 f : P → ℝ) z)
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 t ht r).1 hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 t ht r).1 f).trans hf1)).toReal =
          (velocityFisherInformation U hZ
            (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le r f : P → ℝ)
            (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le r hf0)
            ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le r f).trans hf1)).toReal := by
      rw [uIoc_of_le ht]
      filter_upwards with r hr
      have hpr : (projIcc 0 t ht r : ℝ) = r :=
        congrArg Subtype.val (projIcc_of_mem ht (Ioc_subset_Icc_self hr))
      exact congrArg ENNReal.toReal
        (velocityFisherInformation_congr_ae U hZ _ _ _ hU _ _
          (Eventually.of_forall fun z => by dsimp only; rw [hpr]))
    have h_lin_eq :
        (∫⁻ r, velocityFisherInformation U hZ
          (fun z => (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 t ht r).1 f : P → ℝ) z)
          (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le (projIcc 0 t ht r).1 hf0)
          ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le (projIcc 0 t ht r).1 f).trans hf1)
          ∂volume.restrict (Ioo 0 t)) =
          ∫⁻ r, velocityFisherInformation U hZ
            (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le r f : P → ℝ)
            (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le r hf0)
            ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le r f).trans hf1)
            ∂volume.restrict (Ioo 0 t) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hpr : (projIcc 0 t ht r : ℝ) = r :=
        congrArg Subtype.val (projIcc_of_mem ht (Ioo_subset_Icc_self hr))
      exact velocityFisherInformation_congr_ae U hZ _ _ _ hU _ _
        (Eventually.of_forall fun z => by dsimp only; rw [hpr])
    have h_ii_out : IntervalIntegrable (fun r => (velocityFisherInformation U hZ
        (langevinDensitySemigroupL1 U hU hZ hK γ hγ.le r f : P → ℝ)
        (langevinDensitySemigroupL1_nonneg U hU hZ hK γ hγ.le r hf0)
        ((integral_langevinDensitySemigroupL1 U hU hZ hK γ hγ.le r f).trans hf1)).toReal)
        volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht] at h_ii ⊢
      refine h_ii.congr_fun ?_ measurableSet_Ioo
      intro r hr
      have hpr : (projIcc 0 t ht r : ℝ) = r :=
        congrArg Subtype.val (projIcc_of_mem ht (Ioo_subset_Icc_self hr))
      exact congrArg ENNReal.toReal
        (velocityFisherInformation_congr_ae U hZ _ _ _ hU _ _
          (Eventually.of_forall fun z => by dsimp only; rw [hpr]))
    have h_eb := h_enn_bal 0 (left_mem_Icc.mpr ht) t (right_mem_Icc.mpr ht) ht
    have h_rb := h_real_bal 0 (left_mem_Icc.mpr ht) t (right_mem_Icc.mpr ht) ht
    rw [hproj0, hprojt, hν0, hνt] at h_eb h_rb
    have hkl_t_lt := hkl_lt t (right_mem_Icc.mpr ht)
    rw [hprojt, hνt] at hkl_t_lt
    refine ⟨hkl_t_lt, h_ii_out, ?_, ?_⟩
    · rwa [← h_lin_eq]
    · rwa [← intervalIntegral.integral_congr_ae h_ae_eq]

end Proposition4_8

end SpaceTimeHWI.Kinetic

end


