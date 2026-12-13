/-
Concrete normalized smooth kernels at one shared geometric scale.
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-!
# A normalized shrinking kernel sequence

Normalized bumps centered at zero have inner radius half of `(1/2)^n` and
outer radius `(1/2)^n`. The same literal scale can be used for the time and
space kernels. Their support radii are at most one and tend to zero, including
when the ambient finite-dimensional Hilbert space has dimension zero.

This is ordinary regularization data for compact superposition, with no
assumption of an approximation limit or a source theorem.
-/

public section

open MeasureTheory Filter
open scoped Topology ContDiff

namespace SpaceTimeHWI.Kinetic

/-- There are actual smooth nonnegative normalized kernels at the shared
geometric scale `(1/2)^n`, with exact support-radius bounds and shrinking
supports. The radius bound by one is uniform in the index. -/
theorem exists_normalized_geometric_kernel_sequence
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ κ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ ∞ (κ n) ∧ HasCompactSupport (κ n) ∧
        (∀ x, 0 ≤ κ n x) ∧ Integrable (κ n) volume ∧ (∫ x, κ n x) = 1 ∧
        ∀ x ∈ tsupport (κ n), ‖x‖ ≤ (1 / 2 : ℝ) ^ n ∧ ‖x‖ ≤ 1) ∧
      Tendsto (fun n => Function.support (κ n)) atTop (𝓝 (0 : E)).smallSets := by
  have hε (n : ℕ) : 0 < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
  let b : ℕ → ContDiffBump (0 : E) := fun n =>
    { rIn := (1 / 2 : ℝ) ^ n / 2
      rOut := (1 / 2 : ℝ) ^ n
      rIn_pos := half_pos (hε n)
      rIn_lt_rOut := half_lt_self (hε n) }
  refine ⟨fun n => (b n).normed volume, ?_, ?_⟩
  · intro n
    refine ⟨(b n).contDiff_normed, (b n).hasCompactSupport_normed,
      (b n).nonneg_normed, (b n).integrable_normed, (b n).integral_normed, ?_⟩
    intro x hx
    rw [(b n).tsupport_normed_eq] at hx
    have hxn : ‖x‖ ≤ (1 / 2 : ℝ) ^ n := by
      simpa only [Metric.mem_closedBall, dist_zero_right, b] using hx
    exact ⟨hxn, hxn.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  · apply ContDiffBump.tendsto_support_normed_smallSets
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

end SpaceTimeHWI.Kinetic

end
