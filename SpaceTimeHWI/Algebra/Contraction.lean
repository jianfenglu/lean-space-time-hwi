/-
Scalar contraction iteration for the space-time HWI project.
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import SpaceTimeHWI.Algebra.Partition
public import SpaceTimeHWI.Algebra.Rate
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# From scalar interval contractions to exponential decay

The proof of Corollary 6.3 of arXiv:2611.04831v2 iterates a fixed-interval
contraction, uses entropy monotonicity on the remainder interval, and applies
`1 - δ ≤ exp (-δ)` together with a lower bound on the number of full intervals.
This module formalizes that argument for ordinary real-valued functions.

Nonnegativity, monotonicity, and interval contractions are explicit scalar
hypotheses. They have not thereby been established for a Langevin path.
The kinetic source theorem must later prove and supply these hypotheses.
-/

public section

namespace SpaceTimeHWI.Algebra

/-- Iterate a nonnegative scalar contraction factor over complete intervals. -/
theorem fixed_step_le_geometric {f : ℝ → ℝ} {rate q : ℝ}
    (hrate : 0 < rate) (hq : 0 ≤ q)
    (hstep : ∀ s, 0 ≤ s → f (s + 1 / rate) ≤ q * f s) (n : ℕ) :
    f ((n : ℝ) / rate) ≤ q ^ n * f 0 := by
  have hseq : ∀ k < n, f (((k + 1 : ℕ) : ℝ) / rate) ≤ q * f ((k : ℝ) / rate) := by
    intro k _
    simpa only [Nat.cast_add, Nat.cast_one, add_div] using
      hstep ((k : ℝ) / rate) (div_nonneg (Nat.cast_nonneg k) hrate.le)
  simpa only [Nat.cast_zero, zero_div] using
    le_geom (u := fun k : ℕ ↦ f ((k : ℝ) / rate)) hq n hseq

/-- Bound the power of a contraction factor by the corresponding exponential. -/
theorem one_sub_pow_le_exp_neg_mul {δ : ℝ} (hδ : δ ≤ 1) (n : ℕ) :
    (1 - δ) ^ n ≤ Real.exp (-δ * n) := by
  calc
    (1 - δ) ^ n ≤ Real.exp (-δ) ^ n :=
      pow_le_pow_left₀ (sub_nonneg.mpr hδ) (Real.one_sub_le_exp_neg δ) n
    _ = Real.exp (-δ * n) := by
      rw [← Real.exp_nat_mul, mul_comm (n : ℝ) (-δ)]

/-- A scalar one-interval contraction gives an exponential bound. -/
theorem le_exp_neg_mul_of_le_one_sub_mul {x y δ r : ℝ}
    (hy : 0 ≤ y) (h : x ≤ (1 - δ) * y) (hr : r ≤ δ) :
    x ≤ Real.exp (-r) * y :=
  h.trans ((mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg δ) hy).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hr)) hy))

/-- Fixed-step contraction and monotonicity give exponential decay at long times. -/
theorem fixed_step_le_exp {f : ℝ → ℝ} {rate δ t : ℝ}
    (hrate : 0 < rate) (hδ_nonneg : 0 ≤ δ) (hδ_le : δ ≤ 1)
    (hf_nonneg : ∀ s, 0 ≤ s → 0 ≤ f s)
    (hf_antitone : AntitoneOn f (Set.Ici 0))
    (hstep : ∀ s, 0 ≤ s → f (s + 1 / rate) ≤ (1 - δ) * f s)
    (ht : 1 / rate ≤ t) :
    f t ≤ Real.exp (-(δ / 2) * rate * t) * f 0 := by
  let n : ℕ := ⌊rate * t⌋₊
  have ht_nonneg : 0 ≤ t := (div_pos zero_lt_one hrate).le.trans ht
  have hfloor_time : (n : ℝ) / rate ≤ t := by
    apply (div_le_iff₀ hrate).2
    simpa only [n, mul_comm rate t] using
      Nat.floor_le (mul_nonneg hrate.le ht_nonneg)
  have hhalf := half_mul_le_floor_mul hrate ht
  have hexp : Real.exp (-δ * n) ≤ Real.exp (-(δ / 2) * rate * t) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hhalf hδ_nonneg
    dsimp only [n]
    nlinarith only [hmul]
  calc
    f t ≤ f ((n : ℝ) / rate) :=
      hf_antitone (div_nonneg (Nat.cast_nonneg n) hrate.le) ht_nonneg hfloor_time
    _ ≤ (1 - δ) ^ n * f 0 :=
      fixed_step_le_geometric hrate (sub_nonneg.mpr hδ_le) hstep n
    _ ≤ Real.exp (-δ * n) * f 0 :=
      mul_le_mul_of_nonneg_right (one_sub_pow_le_exp_neg_mul hδ_le n)
        (hf_nonneg 0 le_rfl)
    _ ≤ Real.exp (-(δ / 2) * rate * t) * f 0 :=
      mul_le_mul_of_nonneg_right hexp (hf_nonneg 0 le_rfl)

/-- Assemble the short- and long-time scalar contractions at the kinetic rate.

The two contraction premises must be supplied by the analytic development.
This is not a theorem about a Langevin semigroup.
-/
theorem kinetic_decay_of_scalar_contractions {f : ℝ → ℝ} {ρ γ c δ t : ℝ}
    (hρ : 0 < ρ) (hγ : 0 < γ) (hδ_nonneg : 0 ≤ δ) (hδ_le : δ ≤ 1)
    (hc : 2 * c ≤ δ) (hf_nonneg : ∀ s, 0 ≤ s → 0 ≤ f s)
    (hf_antitone : AntitoneOn f (Set.Ici 0))
    (hstep : ∀ s, 0 ≤ s →
      f (s + 1 / min γ (ρ / γ)) ≤ (1 - δ) * f s)
    (hshort : ∀ s, 0 ≤ s → s ≤ 1 / min γ (ρ / γ) →
      f s ≤ (1 - c * min (ρ * γ * s ^ 3) (min γ (ρ / γ) * s)) * f 0)
    (ht : 0 ≤ t) :
    f t ≤ Real.exp (-c * min (ρ * γ * t ^ 3) (min γ (ρ / γ) * t)) * f 0 := by
  have hrate := kinetic_rate_pos hρ hγ
  by_cases hsmall : t ≤ 1 / min γ (ρ / γ)
  · have h := le_exp_neg_mul_of_le_one_sub_mul (hf_nonneg 0 le_rfl)
      (hshort t ht hsmall) le_rfl
    simpa only [neg_mul] using h
  · have hlarge : 1 / min γ (ρ / γ) ≤ t := (lt_of_not_ge hsmall).le
    have hscale : 1 ≤ min γ (ρ / γ) * t := by
      simpa only [mul_comm t (min γ (ρ / γ))] using (div_le_iff₀ hrate).1 hlarge
    rw [min_eq_right (kinetic_rate_mul_le_cubic hρ hγ ht hscale)]
    refine (fixed_step_le_exp hrate hδ_nonneg hδ_le hf_nonneg hf_antitone
      hstep hlarge).trans ?_
    apply mul_le_mul_of_nonneg_right _ (hf_nonneg 0 le_rfl)
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right hc (mul_nonneg hrate.le ht)
    nlinarith only [hmul]

end SpaceTimeHWI.Algebra

end
