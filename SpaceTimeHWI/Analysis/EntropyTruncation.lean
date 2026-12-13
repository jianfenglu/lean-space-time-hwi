/-
Smooth monotone entropy truncations from literal interval primitives.
-/
module

public import SpaceTimeHWI.Analysis.EntropyTruncationCoefficient
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constructed smooth entropy truncations

The literal interval formula is the second primitive of the positive compactly
supported curvature `entropyCutoff n r / r`, normalized at one. Its first and
second derivatives are bounded for each index. The truncations are nonnegative,
increase with the index, have at most linear growth on nonnegative scalars, and
satisfy `0 ≤ r * beta''(r) ≤ 1`.

For every positive scalar the formula eventually equals `r * log r - r + 1`
exactly. At zero the proof instead integrates the bounded cutoff over `(0,1]`;
it never integrates the singular limiting curvature through zero. This gives
the full monotone entropy approximation, including the vacuum value one.
These are ordinary scalar providers for the kinetic entropy argument. No
kinetic chain rule or entropy identity is asserted in this module.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology ContDiff NNReal

namespace SpaceTimeHWI.Analysis

/-- The literal second primitive with value and derivative zero at one.
Both integrands are genuinely smooth and integrable, including near zero. -/
@[expose] noncomputable def entropyTruncation (n : ℕ) (r : ℝ) : ℝ :=
  r * (∫ s in (1 : ℝ)..r, entropyCurvature n s) -
    ∫ s in (1 : ℝ)..r, entropyCutoff n s

private theorem hasDerivAt_interval_primitive {c : ℝ → ℝ}
    (hc : Continuous c) (r : ℝ) :
    HasDerivAt (fun r => ∫ s in (1 : ℝ)..r, c s) (c r) r :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem contDiff_interval_primitive {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (fun r => ∫ s in (1 : ℝ)..r, c s) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun r => (hasDerivAt_interval_primitive hc.continuous r).differentiableAt, ?_⟩
  have heq : deriv (fun r => ∫ s in (1 : ℝ)..r, c s) = c :=
    funext fun r => (hasDerivAt_interval_primitive hc.continuous r).deriv
  rw [heq]
  exact hc

theorem entropyTruncation_hasDerivAt (n : ℕ) (r : ℝ) :
    HasDerivAt (entropyTruncation n) (∫ s in (1 : ℝ)..r, entropyCurvature n s) r := by
  change HasDerivAt (fun x : ℝ => x * (∫ s in (1 : ℝ)..x, entropyCurvature n s) -
    ∫ s in (1 : ℝ)..x, entropyCutoff n s)
      (∫ s in (1 : ℝ)..r, entropyCurvature n s) r
  have h : HasDerivAt (fun x : ℝ => x * (∫ s in (1 : ℝ)..x, entropyCurvature n s) -
      ∫ s in (1 : ℝ)..x, entropyCutoff n s)
      (1 * (∫ s in (1 : ℝ)..r, entropyCurvature n s) +
        r * entropyCurvature n r - entropyCutoff n r) r := ((hasDerivAt_id r).fun_mul
    (hasDerivAt_interval_primitive (entropyCurvature_contDiff n).continuous r)).fun_sub
      (hasDerivAt_interval_primitive (entropyCutoff_contDiff n).continuous r)
  simpa only [one_mul, mul_entropyCurvature,
    add_sub_cancel_left, add_sub_cancel_right] using h

theorem entropyTruncation_deriv (n : ℕ) (r : ℝ) :
    deriv (entropyTruncation n) r = ∫ s in (1 : ℝ)..r, entropyCurvature n s :=
  (entropyTruncation_hasDerivAt n r).deriv

theorem entropyTruncation_contDiff (n : ℕ) : ContDiff ℝ ∞ (entropyTruncation n) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun r => (entropyTruncation_hasDerivAt n r).differentiableAt, ?_⟩
  have heq : deriv (entropyTruncation n) = fun r => ∫ s in (1 : ℝ)..r, entropyCurvature n s :=
    funext (entropyTruncation_deriv n)
  rw [heq]
  exact contDiff_interval_primitive (entropyCurvature_contDiff n)

theorem entropyTruncation_deriv_hasDerivAt (n : ℕ) (r : ℝ) :
    HasDerivAt (deriv (entropyTruncation n)) (entropyCurvature n r) r := by
  have heq : deriv (entropyTruncation n) = fun r => ∫ s in (1 : ℝ)..r, entropyCurvature n s :=
    funext (entropyTruncation_deriv n)
  rw [heq]
  exact hasDerivAt_interval_primitive (entropyCurvature_contDiff n).continuous r

theorem entropyTruncation_second_deriv (n : ℕ) (r : ℝ) :
    deriv (deriv (entropyTruncation n)) r = entropyCurvature n r :=
  (entropyTruncation_deriv_hasDerivAt n r).deriv

theorem entropyTruncation_one (n : ℕ) : entropyTruncation n 1 = 0 := by
  simp only [entropyTruncation, intervalIntegral.integral_same, mul_zero, sub_zero]

theorem entropyTruncation_deriv_one (n : ℕ) : deriv (entropyTruncation n) 1 = 0 := by
  rw [entropyTruncation_deriv, intervalIntegral.integral_same]

theorem entropyTruncation_zero (n : ℕ) :
    entropyTruncation n 0 = ∫ s in (0 : ℝ)..1, entropyCutoff n s := by
  rw [entropyTruncation, zero_mul, zero_sub, intervalIntegral.integral_symm 0 1, neg_neg]

theorem entropyTruncation_eq_integral (n : ℕ) (r : ℝ) :
    entropyTruncation n r = ∫ s in (1 : ℝ)..r, (r - s) * entropyCurvature n s := by
  have hi1 : IntervalIntegrable (fun s => r * entropyCurvature n s) volume 1 r :=
    (continuous_const.mul (entropyCurvature_contDiff n).continuous).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s => s * entropyCurvature n s) volume 1 r :=
    (continuous_id.mul (entropyCurvature_contDiff n).continuous).intervalIntegrable _ _
  calc
    _ = (∫ s in (1 : ℝ)..r, r * entropyCurvature n s) -
        ∫ s in (1 : ℝ)..r, s * entropyCurvature n s := by
      rw [intervalIntegral.integral_const_mul]
      simp_rw [mul_entropyCurvature]
      rfl
    _ = ∫ s in (1 : ℝ)..r, r * entropyCurvature n s - s * entropyCurvature n s :=
      (intervalIntegral.integral_sub hi1 hi2).symm
    _ = _ := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with s _hs
      ring

theorem entropyTruncation_eq_integral_reverse (n : ℕ) (r : ℝ) :
    entropyTruncation n r = ∫ s in r..(1 : ℝ), (s - r) * entropyCurvature n s := by
  rw [entropyTruncation_eq_integral, intervalIntegral.integral_symm r 1,
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with s _hs
  ring

theorem entropyTruncation_nonneg (n : ℕ) (r : ℝ) : 0 ≤ entropyTruncation n r := by
  rcases le_total 1 r with hr | hr
  · rw [entropyTruncation_eq_integral]
    apply intervalIntegral.integral_nonneg hr
    intro s hs
    exact mul_nonneg (sub_nonneg.mpr hs.2) (entropyCurvature_nonneg n s)
  · rw [entropyTruncation_eq_integral_reverse]
    apply intervalIntegral.integral_nonneg hr
    intro s hs
    exact mul_nonneg (sub_nonneg.mpr hs.1) (entropyCurvature_nonneg n s)

theorem entropyTruncation_monotone (r : ℝ) : Monotone (fun n => entropyTruncation n r) := by
  intro n m hnm
  change entropyTruncation n r ≤ entropyTruncation m r
  rcases le_total 1 r with hr | hr
  · rw [entropyTruncation_eq_integral, entropyTruncation_eq_integral]
    apply intervalIntegral.integral_mono_on hr
      (((continuous_const.sub continuous_id).mul (entropyCurvature_contDiff n).continuous).intervalIntegrable _ _)
      (((continuous_const.sub continuous_id).mul (entropyCurvature_contDiff m).continuous).intervalIntegrable _ _)
    intro s hs
    exact mul_le_mul_of_nonneg_left (entropyCurvature_monotone s hnm) (sub_nonneg.mpr hs.2)
  · rw [entropyTruncation_eq_integral_reverse, entropyTruncation_eq_integral_reverse]
    apply intervalIntegral.integral_mono_on hr
      (((continuous_id.sub continuous_const).mul (entropyCurvature_contDiff n).continuous).intervalIntegrable _ _)
      (((continuous_id.sub continuous_const).mul (entropyCurvature_contDiff m).continuous).intervalIntegrable _ _)
    intro s hs
    exact mul_le_mul_of_nonneg_left (entropyCurvature_monotone s hnm) (sub_nonneg.mpr hs.1)

theorem mul_entropyTruncation_second_deriv (n : ℕ) (r : ℝ) :
    r * deriv (deriv (entropyTruncation n)) r = entropyCutoff n r := by
  rw [entropyTruncation_second_deriv, mul_entropyCurvature]

theorem entropyTruncation_scaled_second_deriv_bounds (n : ℕ) (r : ℝ) :
    0 ≤ r * deriv (deriv (entropyTruncation n)) r ∧
      r * deriv (deriv (entropyTruncation n)) r ≤ 1 := by
  rw [mul_entropyTruncation_second_deriv]
  exact ⟨entropyCutoff_nonneg n r, entropyCutoff_le_one n r⟩

private theorem abs_intervalIntegral_le_global_norm {c : ℝ → ℝ} (hc : Integrable c volume)
    (a b : ℝ) : |∫ s in a..b, c s| ≤ ∫ s, ‖c s‖ := by
  rw [← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans
    (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun s => norm_nonneg (c s)) hc.norm)

theorem entropyTruncation_deriv_bound (n : ℕ) (r : ℝ) :
    |deriv (entropyTruncation n) r| ≤ ∫ s, ‖entropyCurvature n s‖ := by
  rw [entropyTruncation_deriv]
  exact abs_intervalIntegral_le_global_norm (entropyCurvature_integrable n) 1 r

theorem entropyTruncation_bounded_derivatives_and_growth (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ r, |deriv (entropyTruncation n) r| ≤ C) ∧
      (∀ r, |deriv (deriv (entropyTruncation n)) r| ≤ C) ∧
      ∀ r, 0 ≤ r → entropyTruncation n r ≤ C * (r + 1) := by
  let A := ∫ s, ‖entropyCurvature n s‖
  let B := ∫ s, ‖entropyCutoff n s‖
  let C := A + B + (n : ℝ) + 2
  have hA : 0 ≤ A := integral_nonneg fun s => norm_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun s => norm_nonneg _
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hC : 0 ≤ C := by dsimp only [C]; linarith
  refine ⟨C, hC, ?_, ?_, ?_⟩
  · intro r
    exact (entropyTruncation_deriv_bound n r).trans (by dsimp only [C]; linarith)
  · intro r
    rw [entropyTruncation_second_deriv, abs_of_nonneg (entropyCurvature_nonneg n r)]
    exact (entropyCurvature_le n r).trans (by dsimp only [C]; linarith)
  · intro r hr
    have hAr := abs_intervalIntegral_le_global_norm (entropyCurvature_integrable n) 1 r
    have hBr := abs_intervalIntegral_le_global_norm (entropyCutoff_integrable n) 1 r
    calc
      entropyTruncation n r ≤ |r * (∫ s in (1 : ℝ)..r, entropyCurvature n s) -
          ∫ s in (1 : ℝ)..r, entropyCutoff n s| := le_abs_self _
      _ ≤ |r * (∫ s in (1 : ℝ)..r, entropyCurvature n s)| +
          |∫ s in (1 : ℝ)..r, entropyCutoff n s| := abs_sub _ _
      _ ≤ r * A + B := by
        rw [abs_mul, abs_of_nonneg hr]
        exact add_le_add (mul_le_mul_of_nonneg_left hAr hr) hBr
      _ ≤ C * (r + 1) := by dsimp only [C]; nlinarith


/-- The constructed truncation is genuinely globally Lipschitz, as needed
for density traces that converge only in L1. -/
theorem entropyTruncation_exists_lipschitzWith (n : ℕ) :
    ∃ C : ℝ≥0, LipschitzWith C (entropyTruncation n) := by
  obtain ⟨C, hC, hbound, _hsecond, _hgrowth⟩ :=
    entropyTruncation_bounded_derivatives_and_growth n
  refine ⟨⟨C, hC⟩, lipschitzWith_of_nnNorm_deriv_le
    (fun r => (entropyTruncation_hasDerivAt n r).differentiableAt) ?_⟩
  intro r
  change ‖deriv (entropyTruncation n) r‖ ≤ C
  rw [Real.norm_eq_abs]
  exact hbound r

/-- On any fixed positive scalar, the actual integral formula is eventually
exactly the entropy integrand. The proof uses a whole positive compact
interval, never an inverse integral through zero. -/
theorem entropyTruncation_eventually_eq_entropy {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, entropyTruncation n r = r * Real.log r - r + 1 := by
  have hl : 0 < min (1 : ℝ) r := lt_min zero_lt_one hr
  filter_upwards [entropyCutoff_eventually_eq_one_on_Icc (u := max (1 : ℝ) r) hl]
    with n hn
  have hc : (∫ s in (1 : ℝ)..r, entropyCurvature n s) =
      ∫ s in (1 : ℝ)..r, 1 / s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs
    rw [entropyCurvature, hn s ⟨hs.1.le, hs.2⟩]
  have ha : (∫ s in (1 : ℝ)..r, entropyCutoff n s) =
      ∫ _s in (1 : ℝ)..r, (1 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs
    exact hn s ⟨hs.1.le, hs.2⟩
  rw [entropyTruncation, hc, ha,
    integral_one_div_of_pos zero_lt_one hr, intervalIntegral.integral_const]
  simp only [div_one, smul_eq_mul, mul_one]
  ring

/-- The actual vacuum value tends to one. Only the bounded cutoffs are
integrated near zero: they converge to one on `(0,1]`, while their value
at zero itself remains zero for every index. -/
theorem entropyTruncation_tendsto_at_zero :
    Tendsto (fun n => entropyTruncation n 0) atTop (𝓝 1) := by
  have hF : Integrable (fun _s : ℝ => (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (continuous_const.intervalIntegrable 0 1).1
  have hlim := integral_tendsto_of_tendsto_of_monotone
    (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (f := fun n s => entropyCutoff n s) (F := fun _ => (1 : ℝ))
    (fun n => (entropyCutoff_integrable n).integrableOn) hF
    (Eventually.of_forall entropyCutoff_monotone) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact entropyCutoff_tendsto_one hs.1)
  simpa only [entropyTruncation_zero, intervalIntegral.integral_of_le zero_le_one,
    integral_const, Measure.restrict_apply_univ, measureReal_def, Real.volume_Ioc,
    sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, one_mul] using hlim

/-- The full entropy approximation includes every nonnegative density,
with the source vacuum value one. -/
theorem entropyTruncation_tendsto_entropy {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n => entropyTruncation n r) atTop (𝓝 (r * Real.log r - r + 1)) := by
  rcases hr.eq_or_lt with hzero | hpos
  · subst r
    simpa only [zero_mul, sub_zero, zero_add] using entropyTruncation_tendsto_at_zero
  · apply tendsto_const_nhds.congr'
    filter_upwards [entropyTruncation_eventually_eq_entropy hpos] with n hn
    exact hn.symm

/-- Each constructed truncation is bounded above by the genuine entropy
integrand on its source density domain. -/
theorem entropyTruncation_le_entropy (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    entropyTruncation n r ≤ r * Real.log r - r + 1 :=
  ge_of_tendsto (entropyTruncation_tendsto_entropy hr)
    ((eventually_ge_atTop n).mono fun _m hm => entropyTruncation_monotone r hm)

end SpaceTimeHWI.Analysis

end
