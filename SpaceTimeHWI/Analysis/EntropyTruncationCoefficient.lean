/-
Explicit smooth monotone entropy coefficients with positive compact support.
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Literal entropy cutoffs and curvature

The cutoff is the product of two actual smooth transitions, with scale
`n + 2`. Its closed support lies in the positive compact interval
`[1 / (n + 2), n + 2]`; the cutoffs increase to one at every positive
scalar and are eventually exactly one on every fixed positive interval.
At zero every cutoff is zero.

The quotient by the scalar is genuinely smooth: it is identically zero
on a neighborhood of zero, and ordinary smooth division applies elsewhere.
It is nonnegative, monotone in the truncation index, bounded, and genuinely
integrable. These constructive scalar providers prepare the source's
entropy truncations; they do not assert the kinetic chain rule.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace SpaceTimeHWI.Analysis

/-- A literal monotone smooth cutoff supported away from zero and infinity.
It is extended by zero to all nonpositive scalars. -/
@[expose] noncomputable def entropyCutoff (n : ℕ) (r : ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 2) * r - 1) *
    Real.smoothTransition ((n : ℝ) + 2 - r)

/-- The genuine smooth truncated entropy curvature. Its quotient is zero
on a neighborhood of zero; smoothness there is proved by local equality. -/
@[expose] noncomputable def entropyCurvature (n : ℕ) (r : ℝ) : ℝ :=
  entropyCutoff n r / r

theorem entropyCutoff_contDiff (n : ℕ) : ContDiff ℝ ∞ (entropyCutoff n) :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem entropyCutoff_nonneg (n : ℕ) (r : ℝ) : 0 ≤ entropyCutoff n r :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem entropyCutoff_le_one (n : ℕ) (r : ℝ) : entropyCutoff n r ≤ 1 := by
  calc
    entropyCutoff n r ≤ 1 * Real.smoothTransition ((n : ℝ) + 2 - r) :=
      mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _)
    _ ≤ 1 := by simpa only [one_mul] using Real.smoothTransition.le_one ((n : ℝ) + 2 - r)

theorem entropyCutoff_zero_of_le_lower (n : ℕ) {r : ℝ}
    (hr : r ≤ 1 / ((n : ℝ) + 2)) : entropyCutoff n r = 0 := by
  have hc : 0 < (n : ℝ) + 2 := by positivity
  have hm := (le_div_iff₀ hc).mp hr
  unfold entropyCutoff
  rw [Real.smoothTransition.zero_of_nonpos (by nlinarith)]
  exact zero_mul _

theorem entropyCutoff_zero_of_nonpos (n : ℕ) {r : ℝ}
    (hr : r ≤ 0) : entropyCutoff n r = 0 :=
  entropyCutoff_zero_of_le_lower n (hr.trans (by positivity))

theorem entropyCutoff_zero_of_upper_le (n : ℕ) {r : ℝ}
    (hr : (n : ℝ) + 2 ≤ r) : entropyCutoff n r = 0 := by
  unfold entropyCutoff
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hr), mul_zero]

theorem entropyCutoff_eq_one_on_interval (n : ℕ) {r : ℝ}
    (hl : 2 / ((n : ℝ) + 2) ≤ r) (hu : r ≤ (n : ℝ) + 2 - 1) :
    entropyCutoff n r = 1 := by
  have hc : 0 < (n : ℝ) + 2 := by positivity
  have hm := (div_le_iff₀ hc).mp hl
  unfold entropyCutoff
  rw [Real.smoothTransition.one_of_one_le (by nlinarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem entropyCutoff_support_subset (n : ℕ) :
    Function.support (entropyCutoff n) ⊆ Icc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) := by
  intro r hr
  constructor
  · by_contra h
    exact hr (entropyCutoff_zero_of_le_lower n (le_of_lt (not_le.mp h)))
  · by_contra h
    exact hr (entropyCutoff_zero_of_upper_le n (le_of_lt (not_le.mp h)))

theorem entropyCutoff_tsupport_subset (n : ℕ) :
    tsupport (entropyCutoff n) ⊆ Icc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) :=
  closure_minimal (entropyCutoff_support_subset n) isClosed_Icc

theorem entropyCutoff_hasCompactSupport (n : ℕ) : HasCompactSupport (entropyCutoff n) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (entropyCutoff_support_subset n)

theorem entropyCutoff_tsupport_pos (n : ℕ) {r : ℝ} (hr : r ∈ tsupport (entropyCutoff n)) :
    0 < r :=
  lt_of_lt_of_le (by positivity) (entropyCutoff_tsupport_subset n hr).1

theorem entropyCutoff_integrable (n : ℕ) : Integrable (entropyCutoff n) volume :=
  (entropyCutoff_contDiff n).continuous.integrable_of_hasCompactSupport
    (entropyCutoff_hasCompactSupport n)

theorem entropyCutoff_monotone (r : ℝ) : Monotone (fun n => entropyCutoff n r) := by
  intro n m hnm
  change entropyCutoff n r ≤ entropyCutoff m r
  by_cases hr : r ≤ 0
  · rw [entropyCutoff_zero_of_nonpos n hr, entropyCutoff_zero_of_nonpos m hr]
  have hr0 : 0 ≤ r := (not_le.mp hr).le
  have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  apply mul_le_mul
  · exact Real.smoothTransition.monotone (by nlinarith)
  · exact Real.smoothTransition.monotone (by linarith)
  · exact Real.smoothTransition.nonneg _
  · exact Real.smoothTransition.nonneg _

theorem entropyCutoff_eventually_eq_one_on_Icc {l u : ℝ} (hl : 0 < l) :
    ∀ᶠ n : ℕ in atTop, ∀ r ∈ Icc l u, entropyCutoff n r = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max (2 / l) (u + 1))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlc : 2 / l ≤ (n : ℝ) + 2 := by
    have := (le_max_left (2 / l) (u + 1)).trans hN
    linarith
  have huc : u ≤ (n : ℝ) + 2 - 1 := by
    have := (le_max_right (2 / l) (u + 1)).trans hN
    linarith
  intro r hr
  apply entropyCutoff_eq_one_on_interval
  · have hc : 0 < (n : ℝ) + 2 := by positivity
    apply (div_le_iff₀ hc).mpr
    have hp := (div_le_iff₀ hl).mp hlc
    nlinarith [mul_le_mul_of_nonneg_left hr.1 hc.le]
  · exact hr.2.trans huc

theorem entropyCutoff_tendsto_one {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => entropyCutoff n r) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [entropyCutoff_eventually_eq_one_on_Icc (u := r) hr] with n hn
  exact (hn r ⟨le_rfl, le_rfl⟩).symm

theorem entropyCurvature_zero_of_le_lower (n : ℕ) {r : ℝ}
    (hr : r ≤ 1 / ((n : ℝ) + 2)) : entropyCurvature n r = 0 := by
  rw [entropyCurvature, entropyCutoff_zero_of_le_lower n hr, zero_div]

theorem entropyCurvature_contDiff (n : ℕ) : ContDiff ℝ ∞ (entropyCurvature n) := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases hr : r = 0
  · subst r
    apply contDiffAt_const.congr_of_eventuallyEq
    have hc : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    filter_upwards [gt_mem_nhds hc] with x hx
    exact entropyCurvature_zero_of_le_lower n hx.le
  · exact (entropyCutoff_contDiff n).contDiffAt.div contDiffAt_id hr

theorem entropyCurvature_nonneg (n : ℕ) (r : ℝ) : 0 ≤ entropyCurvature n r := by
  by_cases hr : r ≤ 0
  · rw [entropyCurvature, entropyCutoff_zero_of_nonpos n hr, zero_div]
  · exact div_nonneg (entropyCutoff_nonneg n r) (not_le.mp hr).le

theorem entropyCurvature_monotone (r : ℝ) : Monotone (fun n => entropyCurvature n r) := by
  intro n m hnm
  change entropyCurvature n r ≤ entropyCurvature m r
  by_cases hr : r ≤ 0
  · rw [entropyCurvature, entropyCurvature,
      entropyCutoff_zero_of_nonpos n hr, entropyCutoff_zero_of_nonpos m hr]
  · exact div_le_div_of_nonneg_right (entropyCutoff_monotone r hnm) (not_le.mp hr).le

theorem mul_entropyCurvature (n : ℕ) (r : ℝ) : r * entropyCurvature n r = entropyCutoff n r := by
  by_cases hr : r = 0
  · subst r
    rw [zero_mul, entropyCutoff_zero_of_nonpos n le_rfl]
  · unfold entropyCurvature
    rw [mul_comm, div_mul_cancel₀ _ hr]

theorem entropyCurvature_le (n : ℕ) (r : ℝ) : entropyCurvature n r ≤ (n : ℝ) + 2 := by
  by_cases hr : r ≤ 1 / ((n : ℝ) + 2)
  · rw [entropyCurvature_zero_of_le_lower n hr]
    positivity
  have hc : 0 < (n : ℝ) + 2 := by positivity
  have hrp : 0 < r := lt_trans (by positivity : 0 < 1 / ((n : ℝ) + 2)) (not_le.mp hr)
  apply (div_le_iff₀ hrp).mpr
  have hp := (div_lt_iff₀ hc).mp (not_le.mp hr)
  nlinarith [entropyCutoff_le_one n r]

theorem entropyCurvature_hasCompactSupport (n : ℕ) : HasCompactSupport (entropyCurvature n) := by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro r hr
  apply entropyCutoff_support_subset n
  intro hzero
  exact hr (by simp only [entropyCurvature, hzero, zero_div])

theorem entropyCurvature_integrable (n : ℕ) : Integrable (entropyCurvature n) volume :=
  (entropyCurvature_contDiff n).continuous.integrable_of_hasCompactSupport
    (entropyCurvature_hasCompactSupport n)

end SpaceTimeHWI.Analysis

end
