/-
Exact scalar interval coefficients for entropy-decay assembly.
-/
module

public import SpaceTimeHWI.Algebra.Contraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The four-term interval coefficient

These ordinary scalar lemmas analyze the minimum in equation (6.8) of
Li--Lu, arXiv:2611.04831v2, and the two time regimes in the proof of
Corollary 6.3. The coefficient is the literal four-term expression, without
the universal multiplicative constant. No kinetic estimate is encoded in
its definition or established by these algebraic comparisons.

The final implication takes a nonnegative, nonincreasing real function and
its interval contraction as explicit hypotheses. Applying it to entropy
still requires proving those analytic facts for the actual Langevin path.
-/

public section

namespace SpaceTimeHWI.Algebra

/-- The minimum appearing in the source's one-interval contraction factor. -/
@[expose] noncomputable def intervalCoefficient (α ρ γ t : ℝ) : ℝ :=
  min 1 (min (α * γ * t) (min (α ^ 2 * ρ * γ * t ^ 3) (α ^ 2 * ρ * t / γ)))

/-- The coefficient is nonnegative for nonnegative parameters, including time zero. -/
theorem intervalCoefficient_nonneg {α ρ γ t : ℝ}
    (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    0 ≤ intervalCoefficient α ρ γ t := by
  exact le_min zero_le_one (le_min (mul_nonneg (mul_nonneg hα hγ) ht)
    (le_min (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg α) hρ) hγ)
      (pow_nonneg ht _)) (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg α) hρ) ht) hγ)))

/-- The coefficient is strictly positive at every positive time for positive parameters. -/
theorem intervalCoefficient_pos {α ρ γ t : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hγ : 0 < γ) (ht : 0 < t) :
    0 < intervalCoefficient α ρ γ t := by
  exact lt_min zero_lt_one (lt_min (mul_pos (mul_pos hα hγ) ht)
    (lt_min (mul_pos (mul_pos (mul_pos (pow_pos hα _) hρ) hγ) (pow_pos ht _))
      (div_pos (mul_pos (mul_pos (pow_pos hα _) hρ) ht) hγ)))

/-- The coefficient is at most one, independently of the parameter signs. -/
theorem intervalCoefficient_le_one (α ρ γ t : ℝ) : intervalCoefficient α ρ γ t ≤ 1 :=
  min_le_left _ _

/-- In the short-time regime the four-term minimum controls the scaled kinetic minimum.
The endpoint cases `α = 0` and `t = 0` are included. -/
theorem scaled_kinetic_min_le_intervalCoefficient {α ρ γ t : ℝ}
    (hα : 0 ≤ α) (hα_le : α ≤ 1) (hρ : 0 < ρ) (hγ : 0 < γ)
    (ht : 0 ≤ t) (hsmall : t ≤ 1 / min γ (ρ / γ)) :
    α ^ 2 * min (ρ * γ * t ^ 3) (min γ (ρ / γ) * t) ≤
      intervalCoefficient α ρ γ t := by
  have hrate := kinetic_rate_pos hρ hγ
  have hα_sq : α ^ 2 ≤ α := by
    have hm := mul_le_mul_of_nonneg_left hα_le hα
    nlinarith only [hm]
  have htime : min γ (ρ / γ) * t ≤ 1 := by
    simpa only [mul_comm t (min γ (ρ / γ))] using (le_div_iff₀ hrate).1 hsmall
  have hlinear :
      α ^ 2 * min (ρ * γ * t ^ 3) (min γ (ρ / γ) * t) ≤
        α ^ 2 * (min γ (ρ / γ) * t) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg α)
  refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
  · calc
      α ^ 2 * min (ρ * γ * t ^ 3) (min γ (ρ / γ) * t) ≤
          α ^ 2 * (min γ (ρ / γ) * t) := hlinear
      _ ≤ α ^ 2 * 1 := mul_le_mul_of_nonneg_left htime (sq_nonneg α)
      _ ≤ 1 := by simpa only [mul_one] using hα_sq.trans hα_le
  · refine hlinear.trans ?_
    calc
      α ^ 2 * (min γ (ρ / γ) * t) ≤ α * (γ * t) :=
        mul_le_mul hα_sq (mul_le_mul_of_nonneg_right (kinetic_rate_le_friction ρ γ) ht)
          (mul_nonneg hrate.le ht) hα
      _ = α * γ * t := by ring
  · calc
      α ^ 2 * min (ρ * γ * t ^ 3) (min γ (ρ / γ) * t) ≤
          α ^ 2 * (ρ * γ * t ^ 3) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg α)
      _ = α ^ 2 * ρ * γ * t ^ 3 := by ring
  · refine hlinear.trans ?_
    calc
      α ^ 2 * (min γ (ρ / γ) * t) ≤ α ^ 2 * ((ρ / γ) * t) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (min_le_right _ _) ht) (sq_nonneg α)
      _ = α ^ 2 * ρ * t / γ := by ring

/-- At one inverse-rate time the interval coefficient is at least `α²`. -/
theorem sq_le_intervalCoefficient_inv_rate {α ρ γ : ℝ}
    (hα : 0 ≤ α) (hα_le : α ≤ 1) (hρ : 0 < ρ) (hγ : 0 < γ) :
    α ^ 2 ≤ intervalCoefficient α ρ γ (1 / min γ (ρ / γ)) := by
  have hrate := kinetic_rate_pos hρ hγ
  have htime := (div_pos zero_lt_one hrate).le
  have hscale : min γ (ρ / γ) * (1 / min γ (ρ / γ)) = 1 :=
    mul_one_div_cancel hrate.ne'
  have hlarge : 1 ≤ min γ (ρ / γ) * (1 / min γ (ρ / γ)) := hscale.ge
  have hmin : min (ρ * γ * (1 / min γ (ρ / γ)) ^ 3)
      (min γ (ρ / γ) * (1 / min γ (ρ / γ))) = 1 := by
    rw [min_eq_right (kinetic_rate_mul_le_cubic hρ hγ htime hlarge), hscale]
  simpa only [hmin, mul_one] using
    scaled_kinetic_min_le_intervalCoefficient hα hα_le hρ hγ htime le_rfl

/-- The rate-based minimum is exactly the three-term expression in the decay bound. -/
theorem kinetic_min_eq_three_term_min {ρ γ t : ℝ} (ht : 0 ≤ t) :
    min (ρ * γ * t ^ 3) (min γ (ρ / γ) * t) =
      min (ρ * γ * t ^ 3) (min (γ * t) (ρ * t / γ)) := by
  rw [min_mul_of_nonneg γ (ρ / γ) ht, div_mul_eq_mul_div]

/-- An interval contraction with the exact four-term coefficient yields the
source-shaped decay bound with the single constant `c / 2`.

All hypotheses concern an ordinary real function. In particular, the
interval contraction is an explicit analytic obligation, not a conclusion
about entropy or a Langevin semigroup.
-/
theorem kinetic_decay_of_interval_coefficient {f : ℝ → ℝ} {α ρ γ c t : ℝ}
    (hα : 0 < α) (hα_le : α ≤ 1) (hρ : 0 < ρ) (hγ : 0 < γ)
    (hc : 0 < c) (hc_le : c ≤ 1)
    (hf_nonneg : ∀ s, 0 ≤ s → 0 ≤ f s)
    (hf_antitone : AntitoneOn f (Set.Ici 0))
    (hinterval : ∀ s τ, 0 ≤ s → 0 < τ →
      f (s + τ) ≤ (1 - c * intervalCoefficient α ρ γ τ) * f s)
    (ht : 0 ≤ t) :
    f t ≤ Real.exp (-(c / 2) * α ^ 2 *
      min (ρ * γ * t ^ 3) (min (γ * t) (ρ * t / γ))) * f 0 := by
  have hrate := kinetic_rate_pos hρ hγ
  have hδ_nonneg : 0 ≤ c * α ^ 2 := mul_nonneg hc.le (sq_nonneg α)
  have hα_sq : α ^ 2 ≤ 1 := by
    have hm := mul_le_mul hα_le hα_le hα.le zero_le_one
    simpa only [one_mul, pow_two] using hm
  have hδ_le : c * α ^ 2 ≤ 1 := by
    calc
      c * α ^ 2 ≤ c * 1 := mul_le_mul_of_nonneg_left hα_sq hc.le
      _ ≤ 1 := by simpa only [mul_one] using hc_le
  have hstep : ∀ s, 0 ≤ s →
      f (s + 1 / min γ (ρ / γ)) ≤ (1 - c * α ^ 2) * f s := by
    intro s hs
    have hco := mul_le_mul_of_nonneg_left
      (sq_le_intervalCoefficient_inv_rate hα.le hα_le hρ hγ) hc.le
    exact (hinterval s (1 / min γ (ρ / γ)) hs (div_pos zero_lt_one hrate)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hco 1) (hf_nonneg s hs))
  have hshort : ∀ s, 0 ≤ s → s ≤ 1 / min γ (ρ / γ) →
      f s ≤ (1 - (c * α ^ 2 / 2) *
        min (ρ * γ * s ^ 3) (min γ (ρ / γ) * s)) * f 0 := by
    intro s hs hsmall
    by_cases hs_zero : s = 0
    · simp only [hs_zero, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero,
        min_self, sub_zero, one_mul, le_refl]
    · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs_zero)
      have hm_nonneg : 0 ≤ min (ρ * γ * s ^ 3) (min γ (ρ / γ) * s) :=
        le_min (mul_nonneg (mul_nonneg hρ.le hγ.le) (pow_nonneg hs _))
          (mul_nonneg hrate.le hs)
      have hco : (c * α ^ 2 / 2) * min (ρ * γ * s ^ 3) (min γ (ρ / γ) * s) ≤
          c * intervalCoefficient α ρ γ s := by
        calc
          (c * α ^ 2 / 2) * min (ρ * γ * s ^ 3) (min γ (ρ / γ) * s) ≤
              (c * α ^ 2) * min (ρ * γ * s ^ 3) (min γ (ρ / γ) * s) :=
            mul_le_mul_of_nonneg_right (half_le_self hδ_nonneg) hm_nonneg
          _ = c * (α ^ 2 * min (ρ * γ * s ^ 3) (min γ (ρ / γ) * s)) := by ring
          _ ≤ c * intervalCoefficient α ρ γ s := mul_le_mul_of_nonneg_left
            (scaled_kinetic_min_le_intervalCoefficient hα.le hα_le hρ hγ hs hsmall) hc.le
      simpa only [zero_add] using (hinterval 0 s le_rfl hs_pos).trans
        (mul_le_mul_of_nonneg_right (sub_le_sub_left hco 1) (hf_nonneg 0 le_rfl))
  have hdecay := kinetic_decay_of_scalar_contractions hρ hγ hδ_nonneg hδ_le
    (c := c * α ^ 2 / 2) (by linarith only []) hf_nonneg hf_antitone hstep hshort ht
  have hcoeff : -(c * α ^ 2 / 2) = -(c / 2) * α ^ 2 := by ring
  simpa only [kinetic_min_eq_three_term_min ht, hcoeff] using hdecay

end SpaceTimeHWI.Algebra

end
