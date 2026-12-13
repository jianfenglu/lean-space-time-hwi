/-
Weak subsequences, moving tests, and strong convergence in real Hilbert spaces.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hilbert-space convergence tools

These ordinary functional-analytic helpers support the proof of Lemma A.2 in
Li--Lu, arXiv:2611.04831v2. Weak convergence is expressed by the convergence of
actual inner products. Bounded weak subsequences are constructed using Riesz
representation and sequential Banach--Alaoglu. The distributional hypothesis
of the paper must still be used to identify the weak limit of the weighted
fields; none of these lemmas assumes that identification for a paper theorem.
-/

public section

open Filter
open scoped Topology InnerProductSpace

namespace SpaceTimeHWI.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} {l : Filter ι} {u : ι → E} {v : E}

/-- Convergence of squared norms and of the inner product against the proposed
limit implies strong convergence. -/
theorem tendsto_of_tendsto_norm_sq_and_inner
    (hn : Tendsto (fun i => ‖u i‖ ^ 2) l (𝓝 (‖v‖ ^ 2)))
    (hi : Tendsto (fun i => ⟪u i, v⟫_ℝ) l (𝓝 (‖v‖ ^ 2))) :
    Tendsto u l (𝓝 v) := by
  have hs : Tendsto (fun i => ‖u i - v‖ ^ 2) l
      (𝓝 (‖v‖ ^ 2 - 2 * ‖v‖ ^ 2 + ‖v‖ ^ 2)) := by
    simpa only [norm_sub_sq_real] using (hn.sub (hi.const_mul 2)).add_const (‖v‖ ^ 2)
  have hz : ‖v‖ ^ 2 - 2 * ‖v‖ ^ 2 + ‖v‖ ^ 2 = 0 := by ring
  rw [hz] at hs
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hs.sqrt

/-- Weak convergence and convergence of norms imply strong convergence in a
real inner-product space. -/
theorem tendsto_of_inner_tendsto_and_norm_tendsto
    (hi : ∀ w : E, Tendsto (fun i => ⟪u i, w⟫_ℝ) l (𝓝 ⟪v, w⟫_ℝ))
    (hn : Tendsto (fun i => ‖u i‖) l (𝓝 ‖v‖)) : Tendsto u l (𝓝 v) := by
  apply tendsto_of_tendsto_norm_sq_and_inner (hn.pow 2)
  simpa only [real_inner_self_eq_norm_sq] using hi v

/-- The squared norm of a weak limit is bounded by any limit of the squared
norms. Only the inner product against that limit is needed here. -/
theorem norm_sq_le_of_tendsto_norm_sq_and_inner [NeBot l] {a : ℝ}
    (hn : Tendsto (fun i => ‖u i‖ ^ 2) l (𝓝 a))
    (hi : Tendsto (fun i => ⟪u i, v⟫_ℝ) l (𝓝 (‖v‖ ^ 2))) :
    ‖v‖ ^ 2 ≤ a := by
  have hs : Tendsto (fun i => ‖u i - v‖ ^ 2) l
      (𝓝 (a - 2 * ‖v‖ ^ 2 + ‖v‖ ^ 2)) := by
    simpa only [norm_sub_sq_real] using (hn.sub (hi.const_mul 2)).add_const (‖v‖ ^ 2)
  have hnonneg := ge_of_tendsto' hs (fun i => sq_nonneg ‖u i - v‖)
  linarith only [hnonneg]

/-- A bounded family paired with strongly convergent tests has the same
pairing limit as with the fixed limiting test. -/
theorem tendsto_inner_moving_test {w : ι → E} {c a : ℝ}
    (hu : ∀ᶠ i in l, ‖u i‖ ≤ c)
    (hw : Tendsto w l (𝓝 v))
    (hi : Tendsto (fun i => ⟪u i, v⟫_ℝ) l (𝓝 a)) :
    Tendsto (fun i => ⟪u i, w i⟫_ℝ) l (𝓝 a) := by
  have hz : Tendsto (fun i => c * ‖w i - v‖) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hw).const_mul c
  have he : ∀ᶠ i in l, ‖⟪u i, w i - v⟫_ℝ‖ ≤ c * ‖w i - v‖ :=
    hu.mono fun i h => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hd : Tendsto (fun i => ⟪u i, w i - v⟫_ℝ) l (𝓝 0) := squeeze_zero_norm' he hz
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using hd.add hi

/-- A bounded sequence in a separable real Hilbert space has a subsequence
whose inner products converge against every fixed vector. -/
theorem exists_subseq_inner_tendsto_of_norm_bounded
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (u : ℕ → E) (c : ℝ) (hu : ∀ n, ‖u n‖ ≤ c) :
    ∃ (v : E) (φ : ℕ → ℕ), StrictMono φ ∧ ‖v‖ ≤ c ∧
      ∀ w : E, Tendsto (fun n => ⟪u (φ n), w⟫_ℝ) atTop (𝓝 ⟪v, w⟫_ℝ) := by
  let f : ℕ → WeakDual ℝ E := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (u n))
  have hf : ∀ n, f n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) c := by
    intro n
    simpa only [f, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.norm_map] using hu n
  obtain ⟨q, hq, φ, hφ, hconv⟩ := (WeakDual.isSeqCompact_closedBall ℝ E 0 c) hf
  let v : E := (InnerProductSpace.toDual ℝ E).symm q.toStrongDual
  refine ⟨v, φ, hφ, ?_, ?_⟩
  · change ‖(InnerProductSpace.toDual ℝ E).symm q.toStrongDual‖ ≤ c
    rw [LinearIsometryEquiv.norm_map]
    simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hq
  · intro w
    have ht := ((WeakDual.eval_continuous w).tendsto q).comp hconv
    simpa only [Function.comp_def, f, StrongDual.toWeakDual_apply,
      InnerProductSpace.toDual_apply_apply, v, InnerProductSpace.toDual_symm_apply,
      WeakDual.toStrongDual_apply] using ht

end SpaceTimeHWI.Analysis

end
