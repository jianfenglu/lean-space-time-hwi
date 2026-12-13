/-
Scalar algebra for the space-time HWI project.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic estimates used in the HWI-to-LSI argument

These are ordinary scalar lemmas used in the proof of Corollary 5.1 of
Li--Lu, *Space-Time HWI Inequalities and the Wasserstein Current for Kinetic
Equations*, arXiv:2611.04831v2. They do not formalize the measure-theoretic
hypotheses or conclusions of that corollary.

In the intended application, `x` is the time-averaged spatial entropy, `a`
is the intrinsic action, `i` is the averaged velocity Fisher information,
`ρ` is the transport constant, and `α = 1 + K / ρ`. The premise of
`le_quadratic_bound_of_le_sqrt` is an explicitly scalar inequality: the
analytic derivation of that premise remains a separate obligation.
-/

public section

namespace SpaceTimeHWI.Algebra

/-- Completing the square with a positive quadratic coefficient. -/
theorem mul_sub_half_mul_sq_le {k w b : ℝ} (hk : 0 < k) :
    w * b - k / 2 * w ^ 2 ≤ b ^ 2 / (2 * k) := by
  apply (le_div_iff₀ (mul_pos (by norm_num) hk)).2
  nlinarith only [sq_nonneg (k * w - b)]

/-- The spatial completing-square estimate in the proof of Corollary 5.1. -/
theorem mul_sqrt_sub_half_mul_sq_le {k w a : ℝ} (hk : 0 < k) (ha : 0 ≤ a) :
    w * Real.sqrt a - k / 2 * w ^ 2 ≤ a / (2 * k) := by
  simpa only [Real.sq_sqrt ha] using
    (mul_sub_half_mul_sq_le (w := w) (b := Real.sqrt a) hk)

/-- The velocity completing-square estimate, including its factor of three. -/
theorem three_mul_sqrt_sub_three_halves_sq_le {w i : ℝ} (hi : 0 ≤ i) :
    3 * w * Real.sqrt i - 3 / 2 * w ^ 2 ≤ 3 / 2 * i := by
  have h := mul_sqrt_sub_half_mul_sq_le (k := 1) (w := w) (by norm_num) hi
  linarith only [h]

/-- Solve the scalar quadratic inequality used for the semiconvex case.

This lemma does not assert that a kinetic path satisfies its scalar premise.
The scalar statement allows any real `i`; the premise itself controls the discriminant.
-/
theorem le_quadratic_bound_of_le_sqrt {α ρ x a i : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (h : α * x ≤ i + Real.sqrt (2 * a * x / ρ)) :
    x ≤ (Real.sqrt a + Real.sqrt (a + 2 * α * ρ * i)) ^ 2 /
      (2 * α ^ 2 * ρ) := by
  have htx : 0 ≤ 2 * ρ * x := by positivity
  have ht : Real.sqrt (2 * ρ * x) ^ 2 = 2 * ρ * x := Real.sq_sqrt htx
  have hs : Real.sqrt (2 * a * x / ρ) =
      Real.sqrt a * Real.sqrt (2 * ρ * x) / ρ := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [div_pow, mul_pow, Real.sq_sqrt ha, ht]
    field_simp
  rw [hs] at h
  have hm := mul_le_mul_of_nonneg_right h hρ.le
  rw [add_mul, div_mul_cancel₀ _ hρ.ne'] at hm
  have hquad : α * Real.sqrt (2 * ρ * x) ^ 2 ≤
      2 * ρ * i + 2 * Real.sqrt a * Real.sqrt (2 * ρ * x) := by
    calc
      α * Real.sqrt (2 * ρ * x) ^ 2 = 2 * (α * x * ρ) := by rw [ht]; ring
      _ ≤ 2 * (i * ρ + Real.sqrt a * Real.sqrt (2 * ρ * x)) :=
        mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = 2 * ρ * i + 2 * Real.sqrt a * Real.sqrt (2 * ρ * x) := by ring
  have hscaled := mul_le_mul_of_nonneg_left hquad hα.le
  have hsq : (α * Real.sqrt (2 * ρ * x) - Real.sqrt a) ^ 2 ≤
      a + 2 * α * ρ * i := by
    nlinarith only [hscaled, Real.sq_sqrt ha]
  have hroot := Real.le_sqrt_of_sq_le hsq
  have hlin : α * Real.sqrt (2 * ρ * x) ≤
      Real.sqrt a + Real.sqrt (a + 2 * α * ρ * i) := by
    linarith only [hroot]
  have hpow := (sq_le_sq₀ (by positivity : 0 ≤ α * Real.sqrt (2 * ρ * x))
    (by positivity : 0 ≤ Real.sqrt a + Real.sqrt (a + 2 * α * ρ * i))).2 hlin
  rw [mul_pow, ht] at hpow
  apply (le_div_iff₀ (by positivity : 0 < 2 * α ^ 2 * ρ)).2
  nlinarith only [hpow]

/-- Linear relaxation of the explicit quadratic bound in Corollary 5.1. -/
theorem quadratic_bound_le_linear {α ρ a i : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 ≤ a) (hi : 0 ≤ i) :
    (Real.sqrt a + Real.sqrt (a + 2 * α * ρ * i)) ^ 2 / (2 * α ^ 2 * ρ) ≤
      2 * a / (α ^ 2 * ρ) + 2 * i / α := by
  have hsum : 0 ≤ a + 2 * α * ρ * i := by positivity
  have hsq : (Real.sqrt a + Real.sqrt (a + 2 * α * ρ * i)) ^ 2 ≤
      2 * a + 2 * (a + 2 * α * ρ * i) := by
    nlinarith only [sq_nonneg (Real.sqrt a - Real.sqrt (a + 2 * α * ρ * i)),
      Real.sq_sqrt ha, Real.sq_sqrt hsum]
  apply (div_le_iff₀ (by positivity : 0 < 2 * α ^ 2 * ρ)).2
  calc
    (Real.sqrt a + Real.sqrt (a + 2 * α * ρ * i)) ^ 2 ≤
        2 * a + 2 * (a + 2 * α * ρ * i) := hsq
    _ = (2 * a / (α ^ 2 * ρ) + 2 * i / α) * (2 * α ^ 2 * ρ) := by
      field_simp
      ring

/-- A convenient composition of the quadratic estimate and its linear relaxation. -/
theorem le_linear_bound_of_le_sqrt {α ρ x a i : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hi : 0 ≤ i)
    (h : α * x ≤ i + Real.sqrt (2 * a * x / ρ)) :
    x ≤ 2 * a / (α ^ 2 * ρ) + 2 * i / α :=
  (le_quadratic_bound_of_le_sqrt hα hρ hx ha h).trans
    (quadratic_bound_le_linear hα hρ ha hi)

end SpaceTimeHWI.Algebra

end
